import Mathlib.Data.Nat.Choose.Sum
import Helmholtz.P1S6LinearPull

/-! Lemma 6.3, lines 2513–2555. Class C. Derivative budget for the oscillatory scalar product and the scaled force. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smul_bound {a : E → ℝ} {g : E → F} {n : ℕ} {x : E} {C D : ℝ}
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i a x‖ ≤ C)
    (hD : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun y => a y • g y) x‖ ≤ 2^n*C*D := by
  refine (norm_iteratedFDeriv_smul_le (contDiff_infty.mp ha n)
    (contDiff_infty.mp hg n) x (n:=n) le_rfl).trans ?_
  have hs : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← hs,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have h := hC i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (hD _ (Nat.sub_le _ _))
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans h))

theorem add_bound {f g : E → F} {n : ℕ} {x : E} {C D : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hC : ‖iteratedFDeriv ℝ n f x‖ ≤ C) (hD : ‖iteratedFDeriv ℝ n g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun y => f y + g y) x‖ ≤ C+D := by
  rw [fun_iteratedFDeriv_add_apply (contDiff_infty.mp hf n).contDiffAt
    (contDiff_infty.mp hg n).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add hC hD)

#print axioms smul_bound
#print axioms add_bound
end Helmholtz.Instability.P1Flow

