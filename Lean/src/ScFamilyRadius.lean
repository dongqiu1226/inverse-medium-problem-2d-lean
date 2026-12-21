import ScGramRelative
import CnMetricClass

/-!
Lemmas 4.5–4.6, lines 1037–1038. The lower bound for
the phase-space support radius is chosen on the entire
C¹ compact reference family before the medium, center, or
propagation time.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


variable {m : Fn} {𝒩 : Set Fn} {C ρ c τ T : ℝ} {Z : Set Phase}

theorem local_convexity (hb : Bounds m C) (hl : LocalPotential m) (hr : 1 < ρ) :
    ∃ (f : Fn) (d : ℝ), 0 < d ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f d x := by
  obtain ⟨f,e,c,hf,hk,he,hc,hu⟩ := hl ρ hr
  have hC := zero_lt_one.trans_le hb.one
  have hn : NearBall m m ρ e := fun x _ ↦ reflexive_close _ he.le x
  have hconv := hu m hn
  refine ⟨f,c/C,by positivity,hf,hk,?_⟩
  intro x hx
  constructor
  · have hd := hf.differentiable (by simp)
    have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact ⟨Eventually.of_forall hd,hD.differentiable (by simp) x⟩
  intro y
  have hlow : 1/C ≤ m x := (div_le_iff₀ hC).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ (hb.pos x)).mp (hb.inv x))
  calc
    c/C*‖y‖^2 = c*((1/C)*‖y‖^2) := by ring
    _ ≤ c*(m x*‖y‖^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hlow (sq_nonneg _)) hc.le
    _ ≤ _ := hconv x hx y

theorem close_triangle {u v w : Fn} {r s t : ℝ} (hu : C1Close u v r)
    (hv : C1Close v w s) (ht : r+s ≤ t) : C1Close u w t := by
  intro x
  constructor
  · rw [← Real.dist_eq]
    exact (dist_triangle _ (v x) _).trans ((add_le_add
      (by rw [Real.dist_eq]; exact (hu x).1)
      (by rw [Real.dist_eq]; exact (hv x).1)).trans ht)
  · rw [← dist_eq_norm]
    exact (dist_triangle _ (fderiv ℝ v x) _).trans ((add_le_add
      (by rw [dist_eq_norm]; exact (hu x).2)
      (by rw [dist_eq_norm]; exact (hv x).2)).trans ht)


/-- A compact-family version of the support-radius test. Every
sequence violating the uniform conclusion eventually enters one
reference neighborhood with a strictly larger radius. -/
theorem common_radius (hk : compactC1 𝒩) (P : Fn → ℝ → Prop)
    (hl : ∀ m ∈ 𝒩, ∃ d : ℝ, 0 < d ∧
      ∀ n ∈ 𝒩, C1Close n m d → ∀ r, 0 < r → r < d → P n r) :
    ∃ d : ℝ, 0 < d ∧ ∀ m ∈ 𝒩, P m d := by
  by_contra! h
  let r := fun n : ℕ ↦ 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hr' : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hp using fun n ↦ h _ (hr n)
  obtain ⟨m,hm,φ,hφ,hc⟩ := hk f hf
  obtain ⟨d,hd,hu⟩ := hl m hm
  have ht := hr'.comp hφ.tendsto_atTop
  obtain ⟨n,hn,hn'⟩ := ((hc _ hd).and (ht.eventually (Iio_mem_nhds hd))).exists
  exact hp (φ n) (hu _ (hf _) hn _ (hr _) hn')

theorem family_phase_miss_near (hk : compactC1 𝒩)
    (hf : ∀ m ∈ 𝒩, CompleteFlow m) (hd : ∀ m ∈ 𝒩, ContDiff ℝ 1 m)
    (hb : ∀ m ∈ 𝒩, Bounds m C) (hr : 1 < ρ)
    (flat : ∀ m ∈ 𝒩, flatOutside m ρ) (hl : ∀ m ∈ 𝒩, LocalPotential m)
    (hz : IsCompact Z) (hx : ∀ z ∈ Z, ‖z.1‖ ≤ ρ) (he : ∀ z ∈ Z, z.2 ≠ 0)
    (hτ : 0 < τ) (T : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ m ∈ 𝒩, ∀ n : Fn, C1Close n m d → ContDiff ℝ 1 n →
      ∀ x ∈ Z, ∀ t : ℝ, τ ≤ |t| → |t| ≤ T →
      ∀ A B : Set Phase, A ⊆ Metric.closedBall x d → B ⊆ Metric.closedBall x d →
      ¬FlowNear n d t A B := by
  apply common_radius hk
  intro m hm
  obtain ⟨f,c,hc,_,_,hv⟩ := local_convexity (hb m hm) (hl m hm) hr
  have hp (z : Phase) (h : z ∈ Z) : 0 < sampledEnergy m z :=
    div_pos (pow_pos (norm_pos_iff.mpr (he z h)) _) ((hb m hm).pos _)
  obtain ⟨d,hp',hu⟩ := uniform_no_loop (hf m hm) ((hd m hm).differentiable one_ne_zero)
    (hb m hm) (flat m hm) hz hx hp hc hv hτ T
  refine ⟨d/3,by positivity,?_⟩
  rintro n hn hnm r hR hr' a ha hda x hX t ht ht' A B hA hB ⟨z,hz',u,hu',v,hv',h1,h2⟩
  have h3 := (dist_triangle _ _ x).trans (add_le_add h1 (Metric.mem_closedBall.mp (hA hu')))
  have h4 := (dist_triangle _ _ x).trans (add_le_add h2 (Metric.mem_closedBall.mp (hB hv')))
  have hn' : C1Close a m d := close_triangle ha hnm (by linarith)
  have h5 := hu x hX a hn' hda z hz' (by linarith only [h3,hr',hp']) t ht ht'
  linarith only [h5,h4,hr',hp']

theorem family_phase_miss (hk : compactC1 𝒩)
    (hf : ∀ m ∈ 𝒩, CompleteFlow m) (hd : ∀ m ∈ 𝒩, ContDiff ℝ 1 m)
    (hb : ∀ m ∈ 𝒩, Bounds m C) (hr : 1 < ρ)
    (flat : ∀ m ∈ 𝒩, flatOutside m ρ) (hl : ∀ m ∈ 𝒩, LocalPotential m)
    (hz : IsCompact Z) (hx : ∀ z ∈ Z, ‖z.1‖ ≤ ρ) (he : ∀ z ∈ Z, z.2 ≠ 0)
    (hτ : 0 < τ) (T : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ m ∈ 𝒩, ∀ n : Fn, C1Close n m d → ContDiff ℝ 1 n →
      ∀ x ∈ Z, ∀ t : ℝ, τ ≤ |t| → |t| ≤ T →
      ∀ A B : Set Phase, A ⊆ Metric.closedBall x d → B ⊆ Metric.closedBall x d →
      ¬FlowNear m d t A B := by
  obtain ⟨d,hp,miss⟩ := family_phase_miss_near hk hf hd hb hr flat hl hz hx he hτ T
  refine ⟨d,hp,?_⟩
  intro m hm _n _hn _hd
  exact miss m hm m (by intro x; simp [hp.le]) (hd m hm)

#print axioms family_phase_miss_near
#print axioms local_convexity
#print axioms close_triangle
#print axioms common_radius
#print axioms family_phase_miss

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
