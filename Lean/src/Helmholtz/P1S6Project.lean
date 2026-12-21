import Helmholtz.P1S6Remove

/-! Section 6. A uniform resolvent bound away from the selected guided modes. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def residual (q : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | m+1 => remove (residual q f m) (mode q m)

variable {q : ℝ} {f : ℝ → ℝ} {m j : ℕ}

theorem Strong.residual_strong (hf : Strong q f) (hm : (m:ℝ) ≤ q) :
    Strong q (residual q f m) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Nat.cast_succ] at hm
    exact (ih (by linarith)).sub (mode_strong (m:=m) (by linarith)) _

theorem Strong.residual_complement (hf : Strong q f) (hm : (m:ℝ) ≤ q) :
    Complement q m (residual q f m) := by
  induction m with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    rw [Nat.cast_succ] at hm
    exact (ih (by linarith)).remove_next (by linarith)
      (hf.residual_strong (m:=m) (by linarith)).toDecays

theorem Strong.residual_coeff (hf : Strong q f) (hj : (j:ℝ) < q) (hm : m ≤ j) :
    coefficient (residual q f m) (mode q j) = coefficient f (mode q j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ht : (m:ℝ) < j := by exact_mod_cast Nat.lt_of_succ_le hm
    have hr := hf.residual_strong (ht.trans hj).le
    rw [residual,← ih (Nat.le_of_succ_le hm)]
    unfold coefficient
    rw [pair_remove hr.toDecays (mode_regular _ (ht.trans hj)).toDecays
      (mode_regular _ hj).toDecays, mode_orthogonal (Nat.lt_of_succ_le hm) hj,
      mul_zero,sub_zero]

theorem Strong.expansion (hf : Strong q f) (hm : (m:ℝ) ≤ q) (y : ℝ) :
    f y = residual q f m y + ∑ j ∈ Finset.range m,
      coefficient f (mode q j) * mode q j y := by
  induction m with
  | zero => simp [residual]
  | succ m ih =>
    rw [Nat.cast_succ] at hm
    rw [residual,remove,hf.residual_coeff (by linarith) le_rfl,Finset.sum_range_succ]
    linear_combination ih (by linarith)

theorem Strong.residual_contracts (hf : Strong q f) (hm : (m:ℝ) ≤ q) (ξ : ℝ) :
    pair (shifted q ξ (residual q f m)) (shifted q ξ (residual q f m)) ≤
      pair (shifted q ξ f) (shifted q ξ f) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Nat.cast_succ] at hm
    have ht : (m:ℝ) < q := by linarith
    have hr := hf.residual_strong ht.le
    rw [residual, hr.shift_remove ht]
    exact (remove_contracts (hr.shifted_decay ξ) (mode_regular m ht).toDecays
      (mode_pos ht)).trans (ih ht.le)

theorem Strong.residual_bound {ξ : ℝ} (hf : Strong q f) (hm : (m:ℝ) ≤ q)
    (hξ : q-m ≤ |ξ|) :
    (ξ^2-(q-m)^2)^2 * pair (residual q f m) (residual q f m) ≤
      pair (shifted q ξ f) (shifted q ξ f) := by
  have hr := hf.residual_strong hm
  exact ((hf.residual_complement hm).coercivity hm hξ hr.toRegular hr.rhs).trans
    (hf.residual_contracts hm ξ)

#print axioms Strong.residual_strong
#print axioms Strong.residual_complement
#print axioms Strong.residual_coeff
#print axioms Strong.expansion
#print axioms Strong.residual_contracts
#print axioms Strong.residual_bound
end Helmholtz.Instability.P1Strip
