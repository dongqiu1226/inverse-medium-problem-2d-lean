import CnPairEntire

/-!
Proposition 3.3, equations (type) and (circle). The Sobolev factor Y
is retained even if it is zero. Both inputs are controlled at the same z.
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

open Helmholtz.Concentration (basisVec)
open Helmholtz.WaveWindow.FirstWave.PlanarTests (line_deriv dir_off integral_direction_zero disk_integrable)
open Helmholtz.WaveWindow.FirstWave.CommonDisk
  (Exponent plane plane_cont plane_deriv coord first second pair_square pair_norm)


def DualConstant (A : ℝ) :=
  ∀ n m : Medium, OriginalMedium n → OriginalMedium m →
    ∀ (u v : Field) (M N : ℝ), Htwo (17/16) u M → Htwo (17/16) v N →
    ‖pair n m u v‖ ≤ A*M*N*negative n m

def circleScale (T : ℝ) := 6+2*T

variable {n m : Medium} {A D T : ℝ} {U V : ℂ → Field} {u v : Field}

theorem exp_growth (hT : 0 ≤ T) (z : ℂ) :
    ((1+‖z‖)^3*Real.exp (T*|z.im|))^2 ≤ Real.exp (circleScale T*‖z‖) := by
  have hx : 1+‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
  have hy := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) hT)
  apply (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hx 3) hy (by positivity) (by positivity))
    2).trans_eq
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul]
  congr 1
  unfold circleScale
  push_cast
  ring

theorem circle_growth (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hA : 0 < A) (ha : DualConstant A) (hT : 0 ≤ T)
    (hu : EntireFamily n u D T U) (hv : EntireFamily m v D T V) (z : ℂ) :
    ‖scalar n m U V z‖ ≤
      (A*D^2)*(diskNorm 7 u*diskNorm 7 v)*Real.exp (circleScale T*‖z‖)*negative n m := by
  obtain ⟨_,_,_,h₁⟩ := hu
  obtain ⟨_,_,_,h₂⟩ := hv
  have h₀ : (17:ℝ)/16 ≤ 6 := by norm_num
  have he := ha n m hn hm _ _ _ _ ((h₁ z).2.restrict h₀) ((h₂ z).2.restrict h₀)
  have hp := mul_nonneg (mul_nonneg (mul_nonneg hA.le (sq_nonneg D))
    (mul_nonneg (disk_nonneg 7 u) (disk_nonneg 7 v))) (negative_nn n m)
  apply he.trans
  linarith only [mul_le_mul_of_nonneg_left (exp_growth hT z) hp]

#print axioms exp_growth
#print axioms circle_growth

end Helmholtz.Direct.Comparison
end
