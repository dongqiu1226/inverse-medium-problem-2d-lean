import NextA2Phase

/-! Differentiation in the physical variable without a pointwise
regularity assumption on the Fourier representative. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.SobolevJet
open Set Filter MeasureTheory
open Helmholtz.Nontrapping.EscapeGraph
open scoped Topology Real ContDiff

namespace Majorant
variable {a : ℝ} {g : Signal} {b : Plane → ℝ}
    (H : Majorant a g b) (ha : 0 < a)
include H ha

theorem l1 : Integrable (fun ξ => g ξ) := by
  apply H.integrable.mono' (Lp.memLp g).aestronglyMeasurable
  filter_upwards [H.bound] with ξ hξ
  exact (dominates_value ha ξ _).trans hξ

theorem kernel (x : Plane) : Integrable (fun ξ => posPhase x ξ * g ξ) := by
  apply H.integrable.mono'
    ((phase_cont x).aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable)
  filter_upwards [H.bound] with ξ hξ
  rw [Pi.mul_apply,norm_mul,phase_norm,one_mul]
  exact (dominates_value ha ξ _).trans hξ

theorem diff_ae : ∀ᵐ ξ : Plane, ∀ x, ‖changeMap g x ξ‖ ≤ b ξ := by
  filter_upwards [H.bound] with ξ hξ x
  exact (change_bound g x ξ).trans ((dominates_slope ha ξ _).trans hξ)

theorem change_int (x : Plane) : Integrable (changeMap g x) :=
  H.integrable.mono' (change_meas g x) ((H.diff_ae ha).mono fun _ h => h x)

theorem derivative (x : Plane) :
    HasFDerivAt (inverseIntegral (fun ξ => g ξ)) (∫ ξ, changeMap g x ξ) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun y ξ => posPhase y ξ * g ξ) (F':=changeMap g) (x₀:=x) (μ:=volume)
    (s:=univ) (bound:=b) univ_mem
    (Eventually.of_forall fun y => (H.kernel ha y).aestronglyMeasurable)
    (H.kernel ha x) (change_meas g x) ?_ H.integrable
    (Eventually.of_forall fun ξ y _ => change_deriv g y ξ)
  exact (H.diff_ae ha).mono fun _ h x _ => h x

theorem smooth : ContDiff ℝ 1 (inverseIntegral (fun ξ => g ξ)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (H.derivative ha x).differentiableAt,?_⟩
  have he : fderiv ℝ (inverseIntegral (fun ξ => g ξ)) =
      fun x => ∫ ξ, changeMap g x ξ := funext fun x => (H.derivative ha x).fderiv
  rw [he,continuous_iff_continuousAt]
  intro x
  apply continuousAt_of_dominated (bound:=b)
  · exact Eventually.of_forall fun y => change_meas g y
  · exact Eventually.of_forall fun y => (H.diff_ae ha).mono fun _ h => h y
  · exact H.integrable
  refine Eventually.of_forall fun ξ => ?_
  have h : Continuous (fun y => posPhase y ξ) := by
    simp_rw [phase_eq]
    exact (generator ξ).continuous.cexp
  exact ((continuous_const (y:=g ξ)).smul (h.smul (continuous_const (y:=generator ξ)))).continuousAt

theorem value_estimate (x : Plane) : ‖inverseIntegral (fun ξ => g ξ) x‖ ≤ ∫ ξ, b ξ := by
  apply norm_integral_le_of_norm_le H.integrable
  filter_upwards [H.bound] with ξ hξ
  rw [norm_mul,phase_norm,one_mul]
  exact (dominates_value ha ξ _).trans hξ

theorem grad_estimate (x : Plane) :
    ‖fderiv ℝ (inverseIntegral (fun ξ => g ξ)) x‖ ≤ ∫ ξ, b ξ := by
  rw [(H.derivative ha x).fderiv]
  exact norm_integral_le_of_norm_le H.integrable ((H.diff_ae ha).mono fun _ h => h x)

theorem holder_estimate (hu : a ≤ 1) (x y : Plane) :
    ‖fderiv ℝ (inverseIntegral (fun ξ => g ξ)) x -
      fderiv ℝ (inverseIntegral (fun ξ => g ξ)) y‖ ≤ 2*(∫ ξ, b ξ)*‖x-y‖^a := by
  rw [(H.derivative ha x).fderiv,(H.derivative ha y).fderiv,
    ← integral_sub (H.change_int ha x) (H.change_int ha y)]
  refine (norm_integral_le_of_norm_le (H.integrable.const_mul (2*‖x-y‖^a)) ?_).trans_eq ?_
  · filter_upwards [H.bound] with ξ hξ
    exact (change_diff ha hu g x y ξ).trans (mul_le_mul_of_nonneg_left hξ (by positivity))
  rw [integral_const_mul]
  ring

end Majorant
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.SobolevJet
end
