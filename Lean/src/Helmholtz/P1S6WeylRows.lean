import Helmholtz.P1S6FullSymbol
import Helmholtz.P1S6WeylScale

/-! Lemma 6.3, lines 2513–2555. Class C. Coefficients of i[P,T]/h + CP + R in the original h powers. The Weyl product is the full ordered expansion. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Complex
variable (e : OrthonormalBasis (Fin 2) ℝ E) {N b : ℝ}

def term (N : ℝ) (x : Phase E) (i j : ℕ) : ℂ :=
  commCoeff e j (M.p N) (M.T lee e i N) x +
    scale^(i+j) * (weyl e j (M.C e i N) (M.p N) x : ℂ)

def row (N : ℝ) (x : Phase E) (n : ℕ) : ℂ :=
  (M.R lee e n N x : ℂ) + ∑ i ∈ Finset.range (n+1), M.term lee e N x i (n-i)

theorem term_lead (hn : 1 ≤ N) (b : ℝ) (x : E × E) (i : ℕ) :
    M.term lee e N (pin b x) i 0 =
      (M.H N b (M.T lee e i N) x : ℂ) +
      scale^i * ((M.p N (pin b x) * M.C e i N (pin b x) : ℝ) : ℂ) := by
  unfold term
  have ha := (contDiff_infty_iff_fderiv.mp ((M.T_bound lee e i).smooth N hn)).1
  rw [M.leading_complex e hn b x ha,weyl_zero,Nat.add_zero,mul_comm (M.p N _)]

theorem term_high (hn : 1 ≤ N) (x : Phase E) (i j : ℕ) (hj : 0 < j) :
    M.term lee e N x i j =
      (M.D e j N (M.T lee e i N) x : ℂ) + scale^(i+j) * (M.cp e j N (M.C e i N) x : ℂ) := by
  unfold term
  rw [M.higher_complex e hn _ _ hj,M.weyl_cp e hn hj]

theorem row_zero (hn : 1 ≤ N) (adm : M.Admissible N b) (x : E × E) :
    M.row lee e N (pin b x) 0 = (M.Q N x.1 : ℂ) := by
  unfold row
  rw [Finset.sum_range_one,Nat.sub_zero,M.term_lead lee e hn,
    ← M.recover_Q lee e hn adm x]
  push_cast
  ring

theorem earlier_terms (hn : 1 ≤ N) (x : Phase E) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), M.term lee e N x i (n+1-i)) =
      ((∑ i : Fin (n+1), M.D e (n+1-i.val) N (M.T lee e i.val N) x : ℝ) : ℂ) +
      scale^(n+1) * ((∑ i : Fin (n+1), M.cp e (n+1-i.val) N (M.C e i.val N) x : ℝ) : ℂ) := by
  rw [← Fin.sum_univ_eq_sum_range,Complex.ofReal_sum,Complex.ofReal_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  rw [M.term_high lee e hn x i.val _ (by omega), Nat.add_sub_of_le hi.le]

theorem row_succ (hn : 1 ≤ N) (adm : M.Admissible N b) (x : E × E) (n : ℕ) :
    M.row lee e N (pin b x) (n+1) = 0 := by
  unfold row
  rw [Finset.sum_range_succ,Nat.sub_self,M.term_lead lee e hn,M.earlier_terms lee e hn]
  have ht := M.recover_higher lee e hn adm n x
  have hc := M.recover_cp e hn n (pin b x)
  have he := congrArg (fun y : ℝ => (y:ℂ)) ht
  have hd := congrArg (fun y : ℝ => (y:ℂ)) hc
  simp only [Complex.ofReal_zero,Complex.ofReal_add] at he hd
  rw [eq_neg_of_add_eq_zero_right he,eq_neg_of_add_eq_zero_right hd]
  ring

#print axioms term
#print axioms row
#print axioms term_lead
#print axioms term_high
#print axioms row_zero
#print axioms earlier_terms
#print axioms row_succ
end Model
end Helmholtz.Instability.P1Flow

