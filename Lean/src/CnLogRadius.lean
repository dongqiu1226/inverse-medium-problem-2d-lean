import CnBallMass

/-!
Lines 184–190 and 733–744. Keep the logarithm nested exactly as in the
paper. Q takes a real logarithmic budget as its second argument. The
error convention is δ>0, with no a priori smallness assumption.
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


def logError (δ : ℝ) := Real.log (Real.exp 1 + 1/δ)
def Q (K L : ℝ) := K + L / Real.log (Real.exp 1 + L/K)

variable {K L δ : ℝ}

theorem log_one_add_exp {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ Real.log (Real.exp 1 + x) := by
  have hh := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hx)
  rwa [Real.log_exp] at hh

theorem logError_ge (hδ : 0 < δ) : 1 ≤ logError δ :=
  log_one_add_exp (by positivity)

theorem q_lower (hK : 0 < K) (hL : 0 ≤ L) : K ≤ Q K L := by
  have hl := log_one_add_exp (div_nonneg hL hK.le)
  exact le_add_of_nonneg_right (div_nonneg hL (zero_le_one.trans hl))

theorem q_upper (hK : 0 < K) (hL : 0 ≤ L) : Q K L ≤ K+L :=
  add_le_add le_rfl (div_le_self hL (log_one_add_exp (div_nonneg hL hK.le)))

theorem q_identity (hK : 0 < K) (hL : 0 ≤ L) :
    (Q K L-K)*Real.log (Real.exp 1 + L/K) = L := by
  have hl := zero_lt_one.trans_le (log_one_add_exp (div_nonneg hL hK.le))
  rw [Q,add_sub_cancel_left,div_mul_cancel₀ _ hl.ne']

#print axioms log_one_add_exp
#print axioms logError_ge
#print axioms q_lower
#print axioms q_upper
#print axioms q_identity

end Helmholtz.Direct.Comparison
end
