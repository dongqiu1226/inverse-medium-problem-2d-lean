import CnBallMass

/-!
Proposition 3.3, lines 729–730. Scale Lebesgue area in the actual Euclidean
plane, including the boundary of the closed frequency ball. No radial
integral or convention about open versus closed balls is implicit.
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

open Helmholtz.Direct.Interpolation
open Helmholtz.Radial.SignedGraf (Recurrence)


open Helmholtz.Concentration.Shortening.Rounding.Trace (dilation)

def area (R : ℝ) := ∫ _ξ in Metric.closedBall (0:Plane) R, (1:ℝ)

theorem area_nn (R : ℝ) : 0 ≤ area R := integral_nonneg (fun _ ↦ zero_le_one)

theorem area_scale {R : ℝ} (hR : 0 < R) : area R = R^2 * area 1 := by
  let f := (Metric.closedBall (0:Plane) 1).indicator (fun _ ↦ (1:ℝ))
  have he : (Metric.closedBall (0:Plane) R).indicator (fun _ ↦ (1:ℝ)) =
      fun x : Plane ↦ f (R⁻¹ • x) := by
    funext x
    have hm : R⁻¹ • x ∈ Metric.closedBall (0:Plane) 1 ↔
        x ∈ Metric.closedBall (0:Plane) R := by
      rw [Metric.mem_closedBall,Metric.mem_closedBall,dist_zero_right,dist_zero_right,
        norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),inv_mul_le_iff₀ hR,mul_one]
    by_cases h : x ∈ Metric.closedBall (0:Plane) R <;> simp [f,hm,h]
  unfold area
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,he,
    dilation (inv_pos.mpr hR),inv_pow,inv_inv]
  unfold f
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet]

theorem point_weight {n m : Medium} {R N M : ℝ}
    (hR : R ≤ N) (hN : 0 ≤ N) {ξ : Plane} (hξ : ‖ξ‖ ≤ R)
    (hb : ‖hat (contrast n m) ξ‖ ≤ M) :
    powerEnergy (1/2) (contrast n m) ξ ≤ (1+N)^2*M^2 := by
  apply (weight_compare (1/2) 1 (by norm_num) _ _).trans
  rw [powerEnergy,Real.rpow_one]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _) (sq_nonneg _)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hξ.trans hR) 2]

theorem ball_bound_from_pointwise {n m : Medium} {R N M : ℝ}
    (hR : 0 < R) (hRN : R ≤ N) (hM : 0 ≤ M)
    (hb : ∀ ξ : Plane, ‖ξ‖ ≤ R → ‖hat (contrast n m) ξ‖ ≤ M) :
    X n m (1/2) R ≤ Real.sqrt (area 1)*(1+N)^2*M := by
  have hN := hR.trans_le hRN
  have hi : IntegrableOn (fun _ : Plane ↦ (1:ℝ)) (Metric.closedBall (0:Plane) R) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hh : X n m (1/2) R ^ 2 ≤ ((1+N)^2*M^2) * area R := by
    rw [X_square,area,← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall (power_nn _ _)) (hi.const_mul _)
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with ξ hξ
    rw [Metric.mem_closedBall,dist_zero_right] at hξ
    rw [mul_one]
    exact point_weight hRN hN.le hξ (hb ξ hξ)
  rw [area_scale hR] at hh
  apply le_of_sq_le_sq _ (by positivity)
  apply hh.trans
  calc
    _ ≤ ((1+N)^2*M^2) * ((1+N)^2*area 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hR.le (by linarith : R ≤ 1+N) 2) (area_nn 1)) (by positivity)
    _ = _ := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (area_nn 1)]
      ring

#print axioms area_nn
#print axioms area_scale
#print axioms point_weight
#print axioms ball_bound_from_pointwise

end Helmholtz.Direct.Comparison
end
