import WFA1Scale

/-!
Lemma 4.2, source lines 817–831. Quantitative summation of the right
product after division by h. The j-th coefficient is the term with j+2
position derivatives, so only j+1 derivatives carry a smoothing loss.
The remainder bound below is BEFORE division by h. The actual local
composition formula and the coefficient estimates must be provided.
-/
noncomputable section
open Helmholtz.P1S4Moving
namespace Helmholtz.WFA1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At least forty extra terms pay exactly for one inverse power of h.
In particular N=41 suffices for a first order error in the dilated variable. -/
theorem paper_remainder {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (m N : ℕ)
    (hn : 40 + m ≤ N) : h⁻¹ * gap h ^ N ≤ gap h ^ m := by
  have hg : 0 ≤ gap h := Real.rpow_nonneg hh.le _
  have hu : gap h ≤ 1 :=
    Real.rpow_le_one hh.le h1 (by norm_num : (0:ℝ) ≤ 1-39/40)
  have hp : gap h ^ 40 = h := by
    unfold gap
    rw [← Real.rpow_mul_natCast hh.le]
    rw [show (1-39/40:ℝ) * ((40:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  rw [inv_mul_le_iff₀ hh]
  simpa only [hp] using (show gap h ^ N ≤ gap h ^ 40 * gap h ^ m by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hg hu hn)

theorem paper_commutator {h B : ℝ} {N : ℕ} (hh : 0 < h) (h1 : h ≤ 1)
    (hn : 41 ≤ N) (hB : 0 ≤ B)
    (J : Finset ℕ) (A : ℕ → ℝ) (T : ℕ → E) (R P Q : E)
    (ha : ∀ j ∈ J, 0 ≤ A j)
    (jets : ∀ j ∈ J, ‖T j‖ ≤ A j * loss h ^ (j+1))
    (rem : ‖R‖ ≤ B * gap h ^ N)
    (expansion : P - Q = (∑ j ∈ J, ((h : ℝ) ^ (j+1)) • T j) + h⁻¹ • R) :
    ‖P - Q‖ ≤ ((∑ j ∈ J, A j) + B) * gap h := by
  have hg : 0 ≤ gap h := Real.rpow_nonneg hh.le _
  have hu : gap h ≤ 1 :=
    Real.rpow_le_one hh.le h1 (by norm_num : (0:ℝ) ≤ 1-39/40)
  rw [expansion, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro j hj
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh.le _)]
    refine (mul_le_mul_of_nonneg_left (jets j hj) (pow_nonneg hh.le _)).trans ?_
    rw [mul_left_comm, ← mul_pow, step_size hh, pow_succ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hg (pow_le_one₀ hg hu)) (ha j hj)
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    refine (mul_le_mul_of_nonneg_left rem (inv_nonneg.mpr hh.le)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [pow_one] using paper_remainder hh h1 1 N hn) hB

end Helmholtz.WFA1
end
