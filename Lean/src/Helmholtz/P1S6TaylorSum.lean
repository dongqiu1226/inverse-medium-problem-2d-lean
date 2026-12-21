import Helmholtz.P1S6WeylRows

/-! Lemma 6.3, lines 2513–2555. Class C. Triangular summation of the actual Taylor coefficients. Order r−i suffices for the i-th input. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : OrthonormalBasis (Fin 2) ℝ E) {N b : ℝ}

theorem triangle {G : Type*} [AddCommMonoid G] (r : ℕ) (f : ℕ → ℕ → G) :
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range (r-i), f i j) =
    ∑ n ∈ Finset.range r, ∑ i ∈ Finset.range (n+1), f i (n-i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he (i : ℕ) (hi : i ∈ Finset.range (r+1)) :
        (∑ j ∈ Finset.range (r+1-i), f i j) =
          (∑ j ∈ Finset.range (r-i), f i j) + f i (r-i) := by
      have hl := Finset.mem_range.mp hi
      rw [show r+1-i=r-i+1 by omega,Finset.sum_range_succ]
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_range_succ,ih,
      Nat.sub_self,Finset.sum_range_zero,add_zero,Finset.sum_range_succ
        (fun n => ∑ i ∈ Finset.range (n+1), f i (n-i))]

def truncated (r : ℕ) (h : ℂ) (N : ℝ) (x : Phase E) :=
  ∑ i ∈ Finset.range r, h^i * ((M.R lee e i N x : ℂ) +
    ∑ j ∈ Finset.range (r-i), h^j * M.term lee e N x i j)

theorem sum_rows (r : ℕ) (h : ℂ) (N : ℝ) (x : Phase E) :
    M.truncated lee e r h N x =
      ∑ n ∈ Finset.range r, h^n * M.row lee e N x n := by
  unfold truncated row
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  have he := triangle r (fun i j => h^i * (h^j * M.term lee e N x i j))
  rw [he]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem truncated_exact (hn : 1 ≤ N) (adm : M.Admissible N b)
    {r : ℕ} (hr : 0 < r) (h : ℂ) (x : E × E) :
    M.truncated lee e r h N (pin b x) = (M.Q N x.1 : ℂ) := by
  rw [M.sum_rows,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hr) ?_]
  · rw [pow_zero,one_mul,M.row_zero lee e hn adm]
  rintro (_|n) _ hne
  · exact (hne rfl).elim
  rw [M.row_succ lee e hn adm,mul_zero]

#print axioms triangle
#print axioms truncated
#print axioms sum_rows
#print axioms truncated_exact
end Model
end Helmholtz.Instability.P1Flow

