import CnReplace

/-!
Absorb the positive-frequency loss in the approximation while keeping half
the exponential rate. The contrast may vanish and the estimate remains exact.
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


def polynomialCost (c : ℝ) := loss (Real.exp (-(c/2))) 3
def replacingCost (A L D c : ℝ) := A*(2*L*D*polynomialCost c+L^2)

variable {k c A L D : ℝ} {N : ℕ}

theorem polynomialCost_pos (c : ℝ) : 0 < polynomialCost c := loss_positive _ _

theorem replacingCost_pos (hA : 0 < A) (hL : 0 < L) (hD : 0 ≤ D) (c : ℝ) :
    0 < replacingCost A L D c := by
  have hh := polynomialCost_pos c
  unfold replacingCost
  positivity

theorem half_poly (hk : 0 < k) (hc : 0 < c) (hN : 16*k ≤ (N:ℝ)) :
    (1+k)^3*Real.exp (-c*(N:ℝ)) ≤ polynomialCost c*Real.exp (-(c/2)*(N:ℝ)) := by
  have hn : 1 ≤ (N:ℝ) := by
    have hp : 0 < (N:ℝ) := by linarith
    have hh : 0 < N := by exact_mod_cast hp
    exact_mod_cast (show 1 ≤ N from hh)
  have he : Real.exp (-(c/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ht := geometric_loss (Real.exp_pos _) he (show (0:ℝ) < 3 by norm_num)
    zero_lt_one hn
  rw [Real.rpow_neg (by positivity),show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),← Real.exp_nat_mul,mul_comm (N:ℝ)] at ht
  have hh : (1+k)^3*Real.exp (-(c/2)*(N:ℝ)) ≤ polynomialCost c := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+k ≤ 1+(N:ℝ)) _)
      (Real.exp_pos _).le).trans (by simpa [polynomialCost] using ht)
  rw [show -c*(N:ℝ) = -(c/2)*(N:ℝ) + -(c/2)*(N:ℝ) by ring,
    Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

theorem half_square (hc : 0 < c) (N : ℕ) :
    Real.exp (-c*(N:ℝ))^2 ≤ Real.exp (-(c/2)*(N:ℝ)) := by
  rw [pow_two,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) N)]

theorem residual_factor (hk : 0 < k) (hc : 0 < c) (hN : 16*k ≤ (N:ℝ))
    (hA : 0 < A) (hL : 0 < L) (hD : 0 ≤ D) {X Y Z : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    A*((L*Real.exp (-c*(N:ℝ))*X)*(D*(1+k)^3*Y) +
      (D*(1+k)^3*X)*(L*Real.exp (-c*(N:ℝ))*Y) +
      (L*Real.exp (-c*(N:ℝ))*X)*(L*Real.exp (-c*(N:ℝ))*Y))*Z ≤
      (X*Y)*(replacingCost A L D c*Real.exp (-(c/2)*(N:ℝ))*Z) := by
  have h₁ := mul_le_mul_of_nonneg_left (half_poly hk hc hN)
    (show 0 ≤ A*2*L*D*X*Y*Z by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (half_square hc N)
    (show 0 ≤ A*L^2*X*Y*Z by positivity)
  unfold replacingCost
  linarith only [h₁,h₂]

#print axioms polynomialCost_pos
#print axioms replacingCost_pos
#print axioms half_poly
#print axioms half_square
#print axioms residual_factor

end Helmholtz.Direct.Comparison
end
