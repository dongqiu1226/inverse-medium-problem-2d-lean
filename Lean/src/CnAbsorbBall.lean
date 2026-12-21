import CnBallVolume

/-!
Proposition 3.3. The same 1/28 is used for both the recovered radius
and the final error exponent. One quarter of the initial exponential gain
absorbs the harmonic input and another quarter absorbs area and weight.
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


def ballRate : ℝ := 1/28

def ballCost (P W : ℝ) := 1+W+64*Real.sqrt (area 1)*P

theorem ballRate_pos : 0 < ballRate := by norm_num [ballRate]

theorem ballCost_pos {P W : ℝ} (hP : 0 < P) (hW : 0 < W) : 0 < ballCost P W := by
  unfold ballCost
  positivity

theorem polynomial_factor {x : ℝ} (hx : 0 ≤ x) :
    (1+x)^2*Real.exp (x/4) ≤ 64*Real.exp (x/2) := by
  have hh : 1+x ≤ 8*Real.exp (x/8) := by linarith [Real.add_one_le_exp (x/8)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2)
    (Real.exp_pos (x/4)).le).trans_eq
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  norm_num <;> ring_nf

theorem amplify {K P W X Y : ℝ} {N : ℕ}
    (hK : 0 < K) (hP : 0 < P) (hW : 0 < W) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    Real.sqrt (area 1)*(1+(N:ℝ))^2*(P*Real.exp ((N:ℝ)/4)*
      (Real.exp (W*penalty K N)*X + Real.exp (-(N:ℝ))*Y)) ≤
    ballCost P W*(Real.exp (ballCost P W*penalty K N)*X +
      Real.exp (-ballRate*(N:ℝ))*Y) := by
  let q := Real.exp (W*penalty K N)*X + Real.exp (-(N:ℝ))*Y
  have hq : 0 ≤ q := by unfold q; positivity
  have h₁ : 64*Real.sqrt (area 1)*P ≤ ballCost P W :=
    le_add_of_nonneg_left (by positivity)
  have h₂ : W+1 ≤ ballCost P W := by
    rw [add_comm W]
    exact le_add_of_nonneg_right (by positivity)
  have h₃ : Real.exp ((N:ℝ)/2)*q ≤
      Real.exp (ballCost P W*penalty K N)*X+Real.exp (-ballRate*(N:ℝ))*Y := by
    unfold q
    rw [mul_add,← mul_assoc,← mul_assoc _ _ Y,← Real.exp_add,← Real.exp_add]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) hX
      have hh := mul_le_mul_of_nonneg_right h₂ (penalty_nn hK N)
      linarith [penalty_ge hK N,(show 0 ≤ (N:ℝ) by positivity)]
    · apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) hY
      unfold ballRate
      linarith [(show 0 ≤ (N:ℝ) by positivity)]
  calc
    _ = Real.sqrt (area 1)*P*q*((1+(N:ℝ))^2*Real.exp ((N:ℝ)/4)) := by unfold q; ring
    _ ≤ Real.sqrt (area 1)*P*q*(64*Real.exp ((N:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left (polynomial_factor (by positivity)) (by positivity)
    _ = 64*Real.sqrt (area 1)*P*(Real.exp ((N:ℝ)/2)*q) := by ring
    _ ≤ _ := mul_le_mul h₁ h₃ (by positivity) (ballCost_pos hP hW).le

#print axioms ballRate_pos
#print axioms ballCost_pos
#print axioms polynomial_factor
#print axioms amplify

end Helmholtz.Direct.Comparison
end
