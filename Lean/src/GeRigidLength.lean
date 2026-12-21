import GeArcData
import GeWKBOpenChart

/-!
Lemma 5.3, lines 1557–1581. Classification C.
Use the disk infimum of the optical metric, including paths meeting
the boundary. A length lower bound for any initial segment is needed
to show that a short minimizer cannot leave the Euclidean collar.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

abbrev Index := Plane → ℝ
abbrev Traces := ℝ → ℝ → ℝ

def circulation (b : ℝ) := 2*π*b

def time (b : ℝ) (n : Index) (s t : ℝ) :=
  distance b (boundaryPoint b s) (boundaryPoint b t) n

def difference (b : ℝ) (n m : Index) : Traces :=
  fun s t ↦ time b n s t - time b m s t

def CollarMedium (b : ℝ) (n : Index) :=
  ContinuousOn n (disk b) ∧ (∀ x ∈ disk b, 0 < n x) ∧ ∀ x, 1 ≤ ‖x‖ → n x = 1

variable {b c t : ℝ} {γ : Arc} {x y : Plane} {n : Index}

theorem circulation_pos (hb : 0 < b) : 0 < circulation b := by
  unfold circulation
  positivity

theorem CollarMedium.minimum (h : CollarMedium b n) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ disk b, c ≤ Real.sqrt (n x) := by
  have hk : IsCompact (disk b) := isCompact_closedBall _ _
  obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn ⟨0,mem_closedBall_self hb.le⟩ h.1.sqrt
  exact ⟨_,Real.sqrt_pos.mpr (h.2.1 x hx),fun y hy ↦ hm hy⟩

theorem derivative_integral (h : Admissible b x y γ) (ht : t ∈ seg) :
    (∫ u in (0:ℝ)..t, derivWithin γ seg u) = γ t-x := by
  have hu : Icc (0:ℝ) t ⊆ seg := Icc_subset_Icc le_rfl ht.2
  have hi : IntervalIntegrable (derivWithin γ seg) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (h.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono hu
  rw [← h.2.1]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (h.1.continuousOn.mono hu) _ hi
  intro u hu'
  exact (h.1.differentiableOn one_ne_zero u (hu (Ioo_subset_Icc_self hu'))).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hu'.1 (hu'.2.trans_le ht.2))

theorem length_controls (hh : Admissible b x y γ) (hn : ContinuousOn n (disk b))
    (hc : 0 ≤ c) (hl : ∀ u ∈ seg, c ≤ Real.sqrt (n (γ u))) (ht : t ∈ seg) :
    c*‖γ t-x‖ ≤ length n γ := by
  let f := fun u ↦ Real.sqrt (n (γ u)) * spd γ u
  have hcont : ContinuousOn f seg :=
    (hn.comp hh.1.continuousOn hh.2.2.2).sqrt.mul
      (hh.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm
  have h₀ : IntervalIntegrable f volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hcont.mono (Icc_subset_Icc le_rfl ht.2)
  have h₁ : IntervalIntegrable f volume t 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.2]
    exact hcont.mono (Icc_subset_Icc ht.1 le_rfl)
  have hu : IntervalIntegrable (fun u ↦ spd γ u) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (hh.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm.mono
      (Icc_subset_Icc le_rfl ht.2)
  change _ ≤ ∫ u in (0:ℝ)..1, f u
  rw [← intervalIntegral.integral_add_adjacent_intervals h₀ h₁,← derivative_integral hh ht]
  apply le_add_of_le_of_nonneg
  · refine (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm ht.1) hc).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.1 (hu.const_mul c) h₀
    intro u h
    exact mul_le_mul_of_nonneg_right (hl u ⟨h.1,h.2.trans ht.2⟩) (norm_nonneg _)
  · exact intervalIntegral.integral_nonneg_of_forall ht.2
      (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

#print axioms circulation_pos
#print axioms CollarMedium.minimum
#print axioms derivative_integral
#print axioms length_controls
end Helmholtz.Simple.Rigidity
end
