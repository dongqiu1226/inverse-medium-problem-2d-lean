import CnKernelDifference

/-!
Lemma 2.2 and lines 160–165. Positive rescaling of the integrable
two-dimensional inverse-distance singularity to any cutoff disk. No
particular observation radius or minimum frequency is assumed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)


open Helmholtz.Concentration.Shortening.Rounding.Trace
  (dilated_integrable dilated_integral)
open Helmholtz.Optimality.AngularParity.Disk.Wide (diskMass)

def volDisk (S : ℝ) : Measure Plane := volume.restrict (ball S)

instance volDisk_finite (S : ℝ) : IsFiniteMeasure (volDisk S) where
  measure_univ_lt_top := by
    rw [volDisk,Measure.restrict_apply_univ]
    exact (measure_mono (show ball S ⊆ Metric.closedBall (0:Plane) S from Metric.ball_subset_closedBall)).trans_lt
      (isCompact_closedBall (0:Plane) S).measure_lt_top

theorem scaled_singular {S : ℝ} (hS : 0 < S) (x : Plane) :
    Integrable (fun y ↦ ‖x-y‖⁻¹) (volDisk S) ∧
      (∫ y, ‖x-y‖⁻¹ ∂volDisk S) ≤ S*diskMass := by
  let u := S⁻¹ • x
  let f : Plane → ℝ := (ball 1).indicator (fun y ↦ ‖u-y‖⁻¹)
  let g : Plane → ℝ := (ball S).indicator (fun y ↦ ‖x-y‖⁻¹)
  have hf : Integrable f := (integrable_indicator_iff
    (show MeasurableSet (ball 1) from measurableSet_ball)).mpr (unit_inverse u).1
  have hp (y : Plane) : 0 ≤ f y := by
    by_cases h : y ∈ ball 1
    · rw [show f y = ‖u-y‖⁻¹ from indicator_of_mem h _]
      positivity
    · simp [f,h]
  have he : g = fun y ↦ S*((S⁻¹)^2*f (S⁻¹ • y)) := by
    funext y
    have hm : S⁻¹ • y ∈ ball 1 ↔ y ∈ ball S := by
      rw [mem_ball,mem_ball,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hS.le),
        inv_mul_lt_iff₀ hS,mul_one]
    by_cases h : y ∈ ball S
    · unfold f g u
      rw [indicator_of_mem h,indicator_of_mem (hm.mpr h),← smul_sub,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hS.le),mul_inv_rev,inv_inv]
      have hi : S*(S⁻¹)^2*S = 1 := by field_simp
      calc
        _ = (S*(S⁻¹)^2*S)*‖x-y‖⁻¹ := by rw [hi,one_mul]
        _ = _ := by ring
    · simp [f,g,hm,h]
  constructor
  · apply (integrable_indicator_iff
      (show MeasurableSet (ball S) from measurableSet_ball)).mp
    change Integrable g
    rw [he]
    exact (dilated_integrable (inv_pos.mpr hS) hf hp).const_mul _
  · change (∫ y in ball S, ‖x-y‖⁻¹) ≤ _
    rw [← integral_indicator (show MeasurableSet (ball S) from measurableSet_ball)]
    change (∫ y, g y) ≤ _
    rw [he,integral_const_mul,dilated_integral (inv_pos.mpr hS)]
    apply mul_le_mul_of_nonneg_left _ hS.le
    unfold f
    rw [integral_indicator (show MeasurableSet (ball 1) from measurableSet_ball)]
    exact (unit_inverse u).2

theorem scaled_product {S : ℝ} (hS : 0 < S) :
    Integrable (fun p : Plane × Plane ↦ ‖p.1-p.2‖⁻¹)
      ((volDisk S).prod (volDisk S)) := by
  let f := fun p : Plane × Plane ↦ ‖p.1-p.2‖⁻¹
  have hm : Measurable f := by unfold f; fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun x ↦ (scaled_singular hS x).1),?_⟩
  have he (p) : ‖f p‖ = f p := Real.norm_of_nonneg (by unfold f; positivity)
  simp_rw [he]
  apply (integrable_const (S*diskMass)).mono'
    hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (integral_nonneg (fun y ↦ by unfold f; positivity))]
  exact (scaled_singular hS x).2

#print axioms scaled_singular
#print axioms scaled_product

end Helmholtz.Direct.Comparison
end
