import CnDataBound
import CnPaperSobolev

/-!
Proposition 3.3, lines 690–704. A weighted integral estimate that also
handles zero Sobolev norms. Use the positive regularizations X+ε and Y+ε
before taking the limit. This avoids dividing by the norm of the contrast.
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


variable {a b : Plane → ℝ} {u : Field} {X Y : ℝ}

theorem quadratic_point {A B x y w : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (he : w^2 ≤ A*B) :
    2*x*y*w ≤ y^2*A+x^2*B := by
  have hp := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 4*x^2*y^2 by positivity)
  have hs : 0 ≤ y^2*A+x^2*B := by positivity
  apply le_of_sq_le_sq _ hs
  linarith only [hp,sq_nonneg (y^2*A-x^2*B)]

theorem quadratic_positive (ha : Integrable a) (hb : Integrable b) (hu : Integrable u)
    (hna : ∀ x, 0 ≤ a x) (hnb : ∀ x, 0 ≤ b x)
    (h : ∀ x, ‖u x‖^2 ≤ a x*b x) (hx : 0 < X) (hy : 0 < Y)
    (h₁ : (∫ x, a x) ≤ X^2) (h₂ : (∫ x, b x) ≤ Y^2) :
    ‖∫ x, u x‖ ≤ X*Y := by
  have hi := integral_mono (hu.norm.const_mul (2*X*Y)) ((ha.const_mul (Y^2)).add
    (hb.const_mul (X^2))) (fun x ↦ quadratic_point (hna x) (hnb x) hx.le hy.le
      (norm_nonneg _) (h x))
  simp only [Pi.add_apply] at hi
  rw [integral_add (ha.const_mul (Y^2)) (hb.const_mul (X^2)),
    integral_const_mul,integral_const_mul,integral_const_mul] at hi
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_mul_le_mul_left _ (show 0 < 2*X*Y by positivity)
  linarith only [hi,mul_le_mul_of_nonneg_left h₁ (sq_nonneg Y),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg X)]

theorem quadratic_pair (ha : Integrable a) (hb : Integrable b) (hu : Integrable u)
    (hna : ∀ x, 0 ≤ a x) (hnb : ∀ x, 0 ≤ b x)
    (h : ∀ x, ‖u x‖^2 ≤ a x*b x) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h₁ : (∫ x, a x) ≤ X^2) (h₂ : (∫ x, b x) ≤ Y^2) :
    ‖∫ x, u x‖ ≤ X*Y := by
  have ht : Tendsto (fun ε : ℝ ↦ (X+ε)*(Y+ε)) (𝓝[>] 0) (𝓝 (X*Y)) := by
    simpa only [add_zero] using
      ((show Continuous (fun ε : ℝ ↦ (X+ε)*(Y+ε)) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0)).tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε he
  have he' : 0 < ε := he
  exact quadratic_positive ha hb hu hna hnb h (by positivity) (by positivity)
    (h₁.trans (pow_le_pow_left₀ hx (le_add_of_nonneg_right he'.le) _))
    (h₂.trans (pow_le_pow_left₀ hy (le_add_of_nonneg_right he'.le) _))

#print axioms quadratic_point
#print axioms quadratic_positive
#print axioms quadratic_pair

end Helmholtz.Direct.Comparison
end
