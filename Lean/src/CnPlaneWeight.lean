import CnLocalProduct

/-!
Lemmas 3.1–3.2 and line 664. In dimension two the reciprocal H²
weight is integrable. Recover continuity of the integral Fourier transform
for a general L¹ function by dominated convergence.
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
  (Frame axisMap axes_area point_back point_norm decay decay_integrable)

def invWeight (ξ : Plane) : ℝ := ((1+‖ξ‖^2)^2)⁻¹

theorem invWeight_integrable : Integrable invWeight := by
  let O : Frame := LinearIsometryEquiv.refl ℝ Plane
  let d : ℝ × ℝ → ℝ := fun p ↦ Helmholtz.Concentration.Shortening.Rounding.Trace.decay p.1 * Helmholtz.Concentration.Shortening.Rounding.Trace.decay p.2
  have hi : Integrable d (volume.prod volume) := decay_integrable.mul_prod decay_integrable
  have hh := (axes_area O).symm.integrable_comp_of_integrable hi
  have hc : Continuous invWeight := by
    unfold invWeight
    apply Continuous.inv₀
    · fun_prop
    · intro ξ
      positivity
  apply hh.mono' hc.aestronglyMeasurable
  filter_upwards with ξ
  let p := (axisMap O).symm ξ
  have he : ‖ξ‖^2 = p.1^2+p.2^2 := by
    have ht := point_norm O p.1 p.2
    change ‖(axisMap O) ((axisMap O).symm ξ)‖^2 = _ at ht
    rwa [(axisMap O).apply_symm_apply] at ht
  change ‖invWeight ξ‖ ≤ Helmholtz.Concentration.Shortening.Rounding.Trace.decay p.1 * Helmholtz.Concentration.Shortening.Rounding.Trace.decay p.2
  rw [Real.norm_of_nonneg (show 0 ≤ invWeight ξ by unfold invWeight; positivity),invWeight,he,Helmholtz.Concentration.Shortening.Rounding.Trace.decay,Helmholtz.Concentration.Shortening.Rounding.Trace.decay,
    ← mul_inv_rev]
  simpa only [one_div] using (one_div_le_one_div_of_le (by positivity : 0 < (1+p.2^2)*(1+p.1^2))
    (show (1+p.2^2)*(1+p.1^2) ≤ (1+(p.1^2+p.2^2))^2 by
      nlinarith [sq_nonneg p.1,sq_nonneg p.2,sq_nonneg (p.1^2),
        sq_nonneg (p.2^2),sq_nonneg (p.1*p.2)]))

theorem hat_continuous_l1 {u : Field} (hi : Integrable u) : Continuous (hat u) := by
  let w : Plane → Field := fun ξ x ↦ Complex.exp (-Complex.I*(inner ℝ x ξ:ℂ))
  have hw (ξ) : Continuous (w ξ) := by unfold w; fun_prop
  have hw' (x) : Continuous (fun ξ ↦ w ξ x*u x) := by unfold w; fun_prop
  change Continuous (fun ξ ↦ ((2*π:ℝ):ℂ)⁻¹ * ∫ x, w ξ x*u x)
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro ξ
  refine tendsto_integral_filter_of_dominated_convergence (F := fun η x => w η x*u x)
    (fun x ↦ ‖u x‖)
    (Eventually.of_forall fun η ↦ (hw η).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun η ↦ Eventually.of_forall fun x ↦ by
      simp [norm_mul,w,Complex.norm_exp])
    hi.norm (Eventually.of_forall fun x ↦ (hw' x).tendsto ξ)

theorem weight_dominates (u : Field) (ξ : Plane) :
    ‖hat u ξ‖ ≤ invWeight ξ + powerEnergy 2 u ξ := by
  have h : ‖hat u ξ‖^2 = invWeight ξ * powerEnergy 2 u ξ := by
    rw [invWeight,powerEnergy,Real.rpow_two,inv_mul_cancel_left₀ (show (1+‖ξ‖^2)^2 ≠ 0 by positivity)]
  have hp : 0 ≤ invWeight ξ := by unfold invWeight; positivity
  have hq : 0 ≤ powerEnergy 2 u ξ := by unfold powerEnergy; positivity
  apply le_of_sq_le_sq _ (add_nonneg hp hq)
  nlinarith only [h,sq_nonneg (invWeight ξ),sq_nonneg (powerEnergy 2 u ξ),
    mul_nonneg hp hq]

theorem integrable_hat_h2 {u : Field} {M : ℝ} (hi : Integrable u)
    (hs : Sobolev 2 u M) : Integrable (hat u) :=
  (invWeight_integrable.add hs.1).mono' (hat_continuous_l1 hi).aestronglyMeasurable
    (Eventually.of_forall (weight_dominates u))

#print axioms invWeight_integrable
#print axioms hat_continuous_l1
#print axioms weight_dominates
#print axioms integrable_hat_h2

end Helmholtz.Direct.Comparison
end
