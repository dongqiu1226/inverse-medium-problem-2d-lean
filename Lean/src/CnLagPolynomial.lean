import CnLagCost

/-!
Build the actual complex interpolation polynomial on the selected cells,
establish analyticity and all interpolation equalities, and prove the scaled
bound before choosing the evaluation radius.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
namespace Helmholtz.Direct.Interpolation


open Finset

def interpolant (X : ℕ → ℝ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
  ∑ j ∈ range (N+1), f (X j)*cardinal X N j z

def sampleCost (α : ℝ) (N : ℕ) := ((N:ℝ)+1)*baseCost α^N

variable {α K M : ℝ} {X : ℕ → ℝ} {N j : ℕ} {f : ℂ → ℂ}

theorem sampleCost_pos (hα : α < 1) (N : ℕ) : 0 < sampleCost α N :=
  mul_pos (by positivity) (pow_pos (baseCost_pos hα) _)

theorem separated (hα : α < 1) (hK : 0 < K)
    (hs : ∀ i ≤ N, ∀ l ≤ N, i ≠ l → width α K N*(apart i l:ℝ) ≤ |X i-X l|)
    (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : j ≤ N) (hne : i ≠ j) : X i ≠ X j := by
  have hp := mul_pos (width_pos hα hK N) (show 0 < (apart i j:ℝ)
    by exact_mod_cast apart_pos hne)
  exact sub_ne_zero.mp (abs_pos.mp (hp.trans_le (hs i hi j hj hne)))

theorem interpolant_entire (X : ℕ → ℝ) (N : ℕ) (f : ℂ → ℂ) :
    Differentiable ℂ (interpolant X N f) := by
  unfold interpolant cardinal numerator
  fun_prop

theorem at_sample (hα : α < 1) (hK : 0 < K)
    (hs : ∀ i ≤ N, ∀ l ≤ N, i ≠ l → width α K N*(apart i l:ℝ) ≤ |X i-X l|)
    (f : ℂ → ℂ) (hj : j ≤ N) : interpolant X N f (X j) = f (X j) := by
  rw [interpolant,sum_eq_single_of_mem j (by simp [hj])]
  · have hp := width_pos hα hK N
    have hd : numerator X N j (X j) ≠ 0 := norm_pos_iff.mp
      (lt_of_lt_of_le (by positivity) (denominator hα hK hj hs))
    rw [cardinal,div_self hd,mul_one]
  · intro i hi hne
    have hz : numerator X N i (X j) = 0 := by
      apply prod_eq_zero (member.mpr ⟨hne.symm,hj⟩)
      exact sub_self _
    rw [cardinal,hz,zero_div,mul_zero]

theorem interpolant_bound (hα : α < 1) (hK : 0 < K) (hN : 1 ≤ N)
    (hs : ∀ i ≤ N, ∀ l ≤ N, i ≠ l → width α K N*(apart i l:ℝ) ≤ |X i-X l|)
    (hM : 0 ≤ M) (hf : ∀ j ≤ N, ‖f (X j:ℂ)‖ ≤ M) {q : ℝ} (hq : 0 ≤ q) {z : ℂ}
    (hz : ∀ i ≤ N, q*‖z-(X i:ℂ)‖ ≤ 3*K) :
    q^N * ‖interpolant X N f z‖ ≤ sampleCost α N*M := by
  rw [interpolant]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hq N)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _j ∈ range (N+1), M*baseCost α^N := by
      apply sum_le_sum
      intro j hj
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [norm_mul,mul_left_comm]
      exact mul_le_mul (hf j hj') (cardinal_bound hα hK hN hj' hs hq hz)
        (by positivity) hM
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,sampleCost]
      push_cast
      ring

theorem interpolant_center (hα : α < 1) (hK : 0 < K) (hN : 1 ≤ N)
    (hs : ∀ i ≤ N, ∀ l ≤ N, i ≠ l → width α K N*(apart i l:ℝ) ≤ |X i-X l|)
    (hX : ∀ i ≤ N, |X i| ≤ K)
    (hM : 0 ≤ M) (hf : ∀ j ≤ N, ‖f (X j:ℂ)‖ ≤ M) :
    ‖interpolant X N f 0‖ ≤ sampleCost α N*M := by
  have hh (i : ℕ) (hi : i ≤ N) : 1*‖(0:ℂ)-(X i:ℂ)‖ ≤ 3*K := by
    rw [one_mul,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    linarith [hX i hi]
  simpa only [one_pow,one_mul] using interpolant_bound hα hK hN hs hM hf zero_le_one hh

#print axioms sampleCost_pos
#print axioms separated
#print axioms interpolant_entire
#print axioms at_sample
#print axioms interpolant_bound
#print axioms interpolant_center

end Helmholtz.Direct.Interpolation
end
