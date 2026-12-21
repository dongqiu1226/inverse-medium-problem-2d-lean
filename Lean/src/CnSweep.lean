import CnOrientation

/-!
Appendix A, lines 2735–2736. Outward crossings of the signed
collar are proved from the actual determinant of the material velocity
and tangent. Strict nesting follows also at the initial time, without
using differentiability of an evolution equation at a negative time.
-/
noncomputable section
open Filter Set
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

structure Running (I : Set ℝ) : Prop where
  start : 0 ∈ I
  nonnegative : ∀ t ∈ I, 0 ≤ t
  before : ∀ t ∈ I, Icc 0 t ⊆ I
  positive : ∀ t ∈ I, 0 < t → I ∈ 𝓝 t

structure Immersed (I : Set ℝ) (Y : Family) : Prop where
  diff : ∀ t ∈ I, ∀ u, DifferentiableAt ℝ (Y t) u
  regular : ∀ t ∈ I, ∀ u, 0 < ‖deriv (Y t) u‖
  time : ∀ t ∈ I, ∀ u, ContinuousAt (fun s => Y s u) t
  tangent : ∀ t ∈ I, ∀ u, ContinuousAt (fun s => deriv (Y s) u) t

def Forward (I : Set ℝ) (Y : Family) :=
  ∀ t ∈ I, 0 < t → ∀ u, ∃ v : Plane, HasDerivAt (fun s => Y s u) v t ∧
    0 < wedge (deriv (Y t) u) v

variable {I : Set ℝ} {Y : Family} {φ : Levels} {s t ρ : ℝ} {x : Plane}

theorem Defining.material (h : Defining I Y φ) (ht : t ∈ I) (ho : I ∈ 𝓝 t)
    {u : ℝ} {v : Plane} (hv : HasDerivAt (fun s => Y s u) v t) :
    temporalPart φ t (Y t u) + spatialPart φ t (Y t u) v = 0 := by
  have ha := (h.regular t ht u).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk hv)
  have he : (fun s => φ s (Y s u)) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [ho] with a ha
    exact (h.trace _ ha _).mpr ⟨u,rfl⟩
  have hz : HasDerivAt (fun s => φ s (Y s u)) 0 t :=
    (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he
  have hf := ha.unique hz
  unfold temporalPart spatialPart
  rw [← map_add,show ((1:ℝ),(0:Plane)) + (0,v) = (1,v) by simp]
  exact hf

theorem Defining.outward (h : Defining I Y φ) (hI : Running I)
    (hy : Immersed I Y) (hi : Y 0 = circle ρ) (hρ : 0 < ρ) (hm : Forward I Y)
    (ht : t ∈ I) (ht' : 0 < t) (hx : φ t x = 0) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s => φ s x) d t := by
  obtain ⟨u,rfl⟩ := (h.trace _ ht x).mp hx
  have hn := h.normal_inward hρ hi ht'.le (hI.before _ ht)
    (fun s hs => hy.diff s (hI.before t ht hs) u)
    (fun s hs => hy.regular s (hI.before t ht hs) u)
    (fun s hs => hy.time s (hI.before t ht hs) u)
    (fun s hs => hy.tangent s (hI.before t ht hs) u)
  obtain ⟨v,hv,hv'⟩ := hm t ht ht' u
  have hc := h.material ht (hI.positive t ht ht') hv
  have h₀ := hy.regular _ ht u
  rw [h.normal_formula ht (hy.diff _ ht u) h₀] at hc
  refine ⟨_,?_,time_derivative (h.regular t ht u)⟩
  have hq := mul_neg_of_pos_of_neg (div_pos hv' (sq_pos_of_pos h₀)) hn
  linarith

def Ordered (I : Set ℝ) (φ : Levels) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, s < t → slice φ t ⊆ interior (slice φ s)

theorem Defining.strict_positive (h : Defining I Y φ) (hI : Running I)
    (hy : Immersed I Y) (hi : Y 0 = circle ρ) (hρ : 0 < ρ) (hm : Forward I Y)
    (hs : 0 < s) (ht : t ∈ I) (hst : s < t) (hx : x ∈ slice φ t) :
    φ s x < 0 := by
  have he : Icc s t ⊆ I := (Icc_subset_Icc hs.le le_rfl).trans (hI.before t ht)
  exact strict_inclusion_time hst ((h.time x).mono he)
    (fun u hu => h.outward hI hy hi hρ hm (he hu) (hs.trans_le hu.1)) hx

theorem Defining.starts_inside (h : Defining I Y φ) (hI : Running I)
    (hy : Immersed I Y) (hi : Y 0 = circle ρ) (hρ : 0 < ρ) (hm : Forward I Y)
    (ht : t ∈ I) (ht' : 0 < t) : slice φ t ⊆ slice φ 0 := by
  intro z hz
  change φ 0 z ≤ 0
  by_contra! h₀
  have ha : ∀ᶠ u in 𝓝[I] (0:ℝ), 0 < φ u z := (h.time z _ hI.start).eventually (Ioi_mem_nhds h₀)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp ha
  let s := min (r/2) (t/2)
  have hp : 0 < s := lt_min (half_pos hr) (half_pos ht')
  have hs : s < t := (min_le_right _ _).trans_lt (by linarith)
  have hball : s ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hp]
    exact (min_le_left _ _).trans_lt (by linarith)
  have he : 0 < φ s z := hb ⟨hball,hI.before _ ht ⟨hp.le,hs.le⟩⟩
  exact he.not_ge (h.strict_positive hI hy hi hρ hm hp ht hs hz).le

theorem Defining.nested (h : Defining I Y φ) (hI : Running I)
    (hy : Immersed I Y) (hi : Y 0 = circle ρ) (hρ : 0 < ρ) (hm : Forward I Y) :
    Ordered I φ := by
  intro s hs t ht hst x hx
  rcases (hI.nonnegative _ hs).eq_or_lt with h₀ | h₀
  · subst s
    have hp := half_pos hst
    have hu : t/2 < t := by linarith
    have hv := hI.before t ht (show t/2 ∈ Icc 0 t from ⟨hp.le,hu.le⟩)
    have hh := h.strict_positive hI hy hi hρ hm hp ht hu hx
    exact interior_mono (h.starts_inside hI hy hi hρ hm hv hp) ((h.interior_iff hv).mpr hh)
  · exact (h.interior_iff hs).mpr (h.strict_positive hI hy hi hρ hm h₀ ht hst hx)

theorem Defining.enclosed (h : Defining I Y φ) (hI : Running I)
    (hi : Y 0 = circle ρ) (hρ : 0 < ρ) (ho : Ordered I φ) (ht : t ∈ I)
    (u : ℝ) : ‖Y t u‖ ≤ ρ := by
  have hb := h.initial_disk hI.start hρ (fun v => by rw [hi,circle_norm hρ])
  have hx : Y t u ∈ slice φ t := ((h.trace t ht _).mpr ⟨u,rfl⟩).le
  have hx' : Y t u ∈ slice φ 0 := by
    rcases (hI.nonnegative _ ht).eq_or_lt with he | he
    · subst t
      exact hx
    · exact interior_subset (ho 0 hI.start t ht he hx)
  simpa only [hb,Metric.mem_closedBall,dist_zero_right] using hx'

#print axioms Defining.material
#print axioms Defining.outward
#print axioms Defining.strict_positive
#print axioms Defining.starts_inside
#print axioms Defining.nested
#print axioms Defining.enclosed

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
