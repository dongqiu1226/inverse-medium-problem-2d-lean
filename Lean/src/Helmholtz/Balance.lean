import Mathlib

/-! Scalar optimization for the L-infinity step, lines 1414–1428.
Write t = sqrt R, L = sqrt(c Q / 2), b = 2a and x = D^(1/(b+1)).
H covers the prior estimate and the constant in the low/high frequency split.
E is an additional uniform bound on the low-frequency tail term. -/
namespace Helmholtz2D.Balance

theorem optimize {Z H L x E : ℝ} (b : ℕ)
    (hH : 0 ≤ H) (hL : 0 < L) (hx : 0 < x) (hE : 0 ≤ E)
    (prior : Z ≤ H)
    (estimate : ∀ t : ℝ, 1 ≤ t → t ≤ L →
      Z ≤ H * (t * x^(b+1) + (1/t)^b + E)) :
    Z ≤ H * (2*x^b + (1/L)^b + E) := by
  have hxpow : 0 ≤ x^b := pow_nonneg hx.le b
  have hLpow : 0 ≤ (1/L)^b := pow_nonneg (by positivity) b
  by_cases hl : L < 1
  · have h : 1 ≤ 1/L := (le_div_iff₀ hL).mpr (by linarith)
    have h' : 1 ≤ (1/L)^b := one_le_pow₀ h
    exact prior.trans (le_mul_of_one_le_right hH (by linarith))
  by_cases hlarge : 1 < x
  · have h' : 1 ≤ x^b := one_le_pow₀ hlarge.le
    exact prior.trans (le_mul_of_one_le_right hH (by linarith))
  have hsmall : 1 ≤ 1/x := (le_div_iff₀ hx).mpr (by linarith)
  by_cases hc : L ≤ 1/x
  · have hxl := (le_div_iff₀ hx).mp hc
    have hterm : L * x^(b+1) ≤ x^b := by
      calc
        L * x^(b+1) = (L*x) * x^b := by rw [pow_succ]; ring
        _ ≤ 1 * x^b := mul_le_mul_of_nonneg_right hxl hxpow
        _ = x^b := one_mul _
    exact (estimate L (le_of_not_gt hl) le_rfl).trans
      (mul_le_mul_of_nonneg_left (by linarith) hH)
  · have heq : (1/x) * x^(b+1) = x^b := by
      rw [pow_succ]
      field_simp
    have hrec : 1/(1/x) = x := by simp
    have ht := estimate (1/x) hsmall (le_of_not_ge hc)
    rw [heq,hrec] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (by linarith) hH)

/-- Reconnect the integer-power calculation to the data error D. -/
theorem data_rate {D Z H L E : ℝ} (b : ℕ)
    (hD : 0 < D) (hH : 0 ≤ H) (hL : 0 < L) (hE : 0 ≤ E)
    (prior : Z ≤ H)
    (estimate : ∀ t : ℝ, 1 ≤ t → t ≤ L → Z ≤ H * (t * D + (1/t)^b + E)) :
    Z ≤ H * (2 * D ^ ((b : ℝ) / ((b:ℝ)+1)) + (1/L)^b + E) := by
  let x := D ^ (((b+1 : ℕ) : ℝ)⁻¹)
  have hx : 0 < x := Real.rpow_pos_of_pos hD _
  have hid : x^(b+1) = D := Real.rpow_inv_natCast_pow hD.le (Nat.succ_ne_zero b)
  have hpow : D ^ ((b:ℝ) / ((b:ℝ)+1)) = x^b := by
    unfold x
    rw [← Real.rpow_mul_natCast hD.le]
    congr 1
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  rw [hpow]
  apply optimize b hH hL hx hE prior
  intro t ht htl
  rw [hid]
  exact estimate t ht htl

theorem rates : (4:ℝ)/(4+1) = 4/5 ∧ (3:ℝ)/(3+1) = 3/4 := by norm_num

#print axioms optimize
#print axioms data_rate
#print axioms rates
end Helmholtz2D.Balance
