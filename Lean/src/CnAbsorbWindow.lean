import CnWindowCost

/-!
Lemma 3.2 lines 657–659. The geometric decay pays for any fixed polynomial
loss, in particular three source powers, one resolvent power, and two interior
regularity powers. The remaining positive exponent is independent of α, k and N.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.Optimality.AngularParity.Disk (pointKernel cylindrical signedFactor)
open Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial.SignedGraf (band in_band band_step cost sourceMode weighted moments density)


def rootDecay : ℝ := Real.sqrt decay
def retained : ℝ := -Real.log rootDecay
def algebraic (p : ℕ) := loss rootDecay p

theorem rootDecay_pos : 0 < rootDecay := Real.sqrt_pos.mpr decay_pos

theorem rootDecay_lt : rootDecay < 1 := by
  have hp := rootDecay_pos
  have hh : rootDecay^2 = decay := Real.sq_sqrt decay_pos.le
  nlinarith [decay_lt]

theorem retained_pos : 0 < retained :=
  neg_pos.mpr (Real.log_neg rootDecay_pos rootDecay_lt)

theorem algebraic_pos (p : ℕ) : 0 < algebraic p := loss_positive _ _

theorem remaining (N : ℕ) : rootDecay^N = Real.exp (-retained*(N:ℝ)) := by
  rw [retained,neg_neg,mul_comm,Real.exp_nat_mul,Real.exp_log rootDecay_pos]

theorem absorb {p N : ℕ} (hp : 0 < p) (hn : 1 ≤ N) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ N) :
    (1+k)^p*decay^N ≤ algebraic p*Real.exp (-retained*(N:ℝ)) := by
  have ht := geometric_loss rootDecay_pos rootDecay_lt
    (show 0 < (p:ℝ) by exact_mod_cast hp) zero_lt_one (show (1:ℝ) ≤ N by exact_mod_cast hn)
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)] at ht
  have he : (1+k)^p*rootDecay^N ≤ algebraic p := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show 1+k ≤ 1+(N:ℝ) by linarith) p)
      (pow_nonneg rootDecay_pos.le _)).trans ht
  have hs : decay^N = rootDecay^N*rootDecay^N := by
    rw [← mul_pow,← pow_two,rootDecay,Real.sq_sqrt decay_pos.le]
  rw [hs,← mul_assoc,← remaining]
  exact mul_le_mul_of_nonneg_right he (pow_nonneg rootDecay_pos.le _)

theorem sixth_power {k : ℝ} (hk : 0 < k) {N : ℕ} (hn : 1 ≤ N)
    (hk' : 16*k ≤ (N:ℝ)) :
    (1+k)^2 * ((1+k) * (decay^N * (1+k)^3)) ≤
      algebraic 6 * Real.exp (-retained*(N:ℝ)) := by
  have h := absorb (p := 6) (by norm_num) hn hk.le (by linarith : k ≤ (N:ℝ))
  linarith only [h]

#print axioms rootDecay_pos
#print axioms rootDecay_lt
#print axioms retained_pos
#print axioms algebraic_pos
#print axioms remaining
#print axioms absorb
#print axioms sixth_power

end Helmholtz.Direct.Comparison
end
