import NextB3Jets

/-! main.tex 1749–1752. One choice of patch thickness works for all
pairs, including the diagonal limit. We measure distances on the circle
without requiring the endpoint maps to have continuous real lifts. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1000000

def chord (L a t : ℝ) := |Real.sin ((t-a)*π/L)|

variable {L a t x y z r η δ : ℝ}

theorem chord_comm (L a t : ℝ) : chord L a t = chord L t a := by
  unfold chord
  rw [show t-a=-(a-t) by ring,neg_mul,neg_div,Real.sin_neg,abs_neg]

theorem chord_tri (L a t u : ℝ) : chord L a u ≤ chord L a t + chord L t u := by
  unfold chord
  rw [show (u-a)*π/L=(t-a)*π/L + (u-t)*π/L by ring, Real.sin_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

theorem chord_small (hL : 0 < L) (hx : |x| ≤ r) (a : ℝ) :
    chord L a (x+a) ≤ r*π/L := by
  unfold chord
  rw [add_sub_cancel_right]
  refine Real.abs_sin_le_abs.trans ?_
  rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hL]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx Real.pi_pos.le) hL.le

def Guard (L r η : ℝ) :=
  ∀ x ∈ Icc r (L-r), ∀ a : ℝ, η < chord L a (x+a)

theorem guard_exists (hr : 0 < r) (hL : 2*r ≤ L) : ∃ η, 0 < η ∧ Guard L r η := by
  let f := fun x => Real.sin (x*π/L)
  have hL' : 0 < L := by linarith
  have hh : (Icc r (L-r)).Nonempty := ⟨r,le_rfl,by linarith⟩
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn hh hc.continuousOn
  have hp : 0 < f u := by
    have hu' := hr.trans_le hu.1
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hL',mul_comm π]
    exact mul_lt_mul_of_pos_right (by linarith [hu.2]) Real.pi_pos
  refine ⟨f u/2,half_pos hp,?_⟩
  intro x hx a
  unfold chord
  rw [add_sub_cancel_right]
  exact (half_lt_self hp).trans_le ((hmin hx).trans (le_abs_self _))

/-- `core` is a lower bound for the two arclength half-widths
of both Morse charts; `sep` separates the two stationary points. -/
structure Windows (L core sep : ℝ) where
  r : ℝ
  η : ℝ
  δ : ℝ
  limit : 0 < L
  short : 2*core ≤ L
  core_pos : 0 < core
  radius : 0 < r
  small : r ≤ core
  gap : 0 < η
  sep_bound : 4*η ≤ sep
  mid : Guard L core (3*η)
  far : r*π/L ≤ η
  width : 0 < δ
  near : ∀ a t, t ∈ patch L δ a → chord L a t ≤ η
  rim : ∀ x ∈ Icc r (L-r), ∀ a, x+a ∉ patch L δ a

variable {core sep r₀ : ℝ}

theorem windows_exist (hc : 0 < core) (hl : 2*core ≤ L) (hs : 0 < sep) (hr : 0 < r₀) :
    ∃ w : Windows L core sep, w.r ≤ r₀ := by
  have hL : 0 < L := by linarith
  obtain ⟨d,hd,hg⟩ := guard_exists hc hl
  let η := min d sep / 4
  have he : 0 < η := by unfold η; positivity
  let r := min (min r₀ core) (η*L/π)
  have hπ := Real.pi_pos
  have hp : 0 < r := by unfold r; positivity
  have hm : r ≤ core := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨d',hd',hg'⟩ := guard_exists hp (show 2*r ≤ L by linarith)
  let δ := (min η d')^2
  have hn (a t : ℝ) (ht : t ∈ patch L δ a) : chord L a t ≤ min η d' := by
    have ht' : chord L a t ^ 2 ≤ (min η d')^2 := by
      rw [chord,sq_abs]
      exact ht
    exact le_of_sq_le_sq ht' (by positivity)
  refine ⟨⟨r,η,δ,hL,hl,hc,hp,hm,he,?_,?_,?_,by unfold δ; positivity,
    fun a t ht => (hn a t ht).trans (min_le_left _ _),?_⟩,
    (min_le_left _ _).trans (min_le_left _ _)⟩
  · unfold η
    linarith [min_le_right d sep]
  · intro x hx a
    apply lt_of_le_of_lt _ (hg x hx a)
    unfold η
    linarith [min_le_left d sep]
  · rw [div_le_iff₀ hL]
    exact (le_div_iff₀ hπ).mp (min_le_right _ _)
  intro x hx a ha
  exact (hg' x hx a).not_ge ((hn _ _ ha).trans (min_le_right _ _))

namespace Windows
variable (w : Windows L core sep)
include w

theorem outside (ht : 2*w.η ≤ chord L a t) : t ∉ patch L w.δ a := by
  intro hh
  linarith [w.near _ _ hh,w.gap]

theorem slope_region (ht : 2*w.η ≤ chord L a t) (hx : x ∈ Icc (-w.r) w.r) :
    w.η ≤ chord L t (x+a) := by
  have h := (chord_small w.limit (abs_le.mpr hx) a).trans w.far
  have h' := chord_tri L a (x+a) t
  rw [chord_comm L (x+a) t] at h'
  linarith

theorem opposite (ht : chord L a t < 2*w.η) (hy : sep ≤ chord L t y) :
    y ∉ patch L w.δ a := by
  apply w.outside
  have h := chord_tri L t a y
  rw [chord_comm L t a] at h
  linarith [w.sep_bound]

theorem miss (ht : chord L a t < 2*w.η) (hx : x ∈ Icc core (L-core)) :
    x+t ∉ patch L w.δ a := by
  intro hh
  have h := chord_tri L t a (x+t)
  rw [chord_comm L t a] at h
  linarith [w.mid x hx t,w.near _ _ hh]

omit w in
theorem patch_add (hL : 0 < L) : x+L ∈ patch L δ a ↔ x ∈ patch L δ a := by
  have he : (x+L-a)*π/L = (x-a)*π/L+π := by field_simp <;> ring
  simp [patch,chordPhase,he,Real.sin_add_pi]

theorem centered (ht : chord L a t < 2*w.η)
    (hl : -L/2 ≤ x) (hx : x ≤ -core) (hy : core ≤ y) (hr : y ≤ L/2) :
    x+t ∉ patch L w.δ a ∧ y+t ∉ patch L w.δ a ∧
    ∀ s ∈ Ioc y (x+L), s+t ∉ patch L w.δ a := by
  have hs := w.short
  refine ⟨?_,w.miss ht ⟨hy,by linarith⟩,?_⟩
  · rw [← patch_add w.limit,add_right_comm]
    exact w.miss ht ⟨by linarith,by linarith⟩
  intro s hs'
  exact w.miss ht ⟨hy.trans hs'.1.le,by linarith [hs'.2]⟩

theorem edge (a : ℝ) :
    -w.r+a ∉ patch L w.δ a ∧ w.r+a ∉ patch L w.δ a ∧
    ∀ s ∈ Ioc w.r (-w.r+L), s+a ∉ patch L w.δ a := by
  have h := w.small
  have h' := w.short
  refine ⟨?_,w.rim _ ⟨le_rfl,by linarith⟩ _,?_⟩
  · rw [← patch_add w.limit,add_right_comm]
    exact w.rim _ ⟨by linarith,by linarith⟩ _
  intro s hs
  exact w.rim _ ⟨hs.1.le,by linarith [hs.2]⟩ _
end Windows
#print axioms windows_exist
#print axioms Windows.centered
#print axioms Windows.edge
end Helmholtz.Simple.Upper.Adaptive
end
