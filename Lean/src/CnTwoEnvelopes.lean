import CnWholeWindow

/-!
Proposition 3.3, lines 691–725. The same prefactor must work on the
complex circle and the measured real segment. It can be zero when a
harmonic datum has zero norm. The selection does not involve the data.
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


def envelopeCost (a C D L c : ℝ) :=
  max (C*D^2) (max (MeasuredCost a L) (replacingCost C L D c))

theorem envelopeCost_pos {C D L a c : ℝ} (ha : 0 < a) (hL : 0 < L) :
    0 < envelopeCost a C D L c := by
  have hh : 0 < MeasuredCost a L := mul_pos (dataCost_pos ha) (sq_pos_of_pos hL)
  exact hh.trans_le ((le_max_left _ _).trans (le_max_right _ _))

theorem envelope_complex {a C D L c P E Y : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hY : 0 ≤ Y) :
    C*D^2*P*E*Y ≤ envelopeCost a C D L c*P*E*Y :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hP) hE) hY

theorem envelope_real {a C D L c P E U Y V : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hU : 0 ≤ U) (hY : 0 ≤ Y) (hV : 0 ≤ V) :
    P*(MeasuredCost a L*E*U + replacingCost C L D c*Y*V) ≤
      envelopeCost a C D L c*P*(E*U + Y*V) := by
  have h₁ : MeasuredCost a L ≤ envelopeCost a C D L c :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : replacingCost C L D c ≤ envelopeCost a C D L c :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [mul_comm (envelopeCost _ _ _ _ _),mul_assoc P,mul_add (envelopeCost _ _ _ _ _),
    ← mul_assoc _ E,← mul_assoc _ Y]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hE) hU)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hY) hV)) hP

theorem remove_initial {u : ℂ} {a P ξ X Y : ℝ} (ha : 0 < a)
    (hP : P ≤ volumeFactor 7^2 * Real.exp (7*ξ)) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : ‖((2*π:ℝ):ℂ)*u‖ ≤ a*P*(X+2*Y)) :
    ‖u‖ ≤ (a*(1+volumeFactor 7^2)/π)*Real.exp (7*ξ)*(X+Y) := by
  have hπ := Real.pi_pos
  have hp : 0 < 2*π := by positivity
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at h
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ a*P*(X+2*Y) := h
    _ ≤ a*((1+volumeFactor 7^2)*Real.exp (7*ξ))*(2*(X+Y)) := by
      have hh := hP.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hh ha.le)
        (by linarith) (by positivity) (by positivity)
    _ = _ := by field_simp <;> ring

#print axioms envelopeCost_pos
#print axioms envelope_complex
#print axioms envelope_real
#print axioms remove_initial

end Helmholtz.Direct.Comparison
end
