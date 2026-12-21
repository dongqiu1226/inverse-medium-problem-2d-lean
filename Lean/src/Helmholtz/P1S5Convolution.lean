import Mathlib

/-!
Class C. Lemma 5.9, source/main.tex 3021–3028, 3102–3112.
Formal products are Cauchy products. Commutativity and associativity
are inherited from power series. Every differential operation below
uses a finite prefix of the series.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Finset
set_option maxHeartbeats 1450000

abbrev SeqC := ℕ → ℂ

def prodC (x y : SeqC) (n : ℕ) := ∑ i ∈ range (n+1), x i * y (n-i)

def consC (c : ℂ) (x : SeqC) : SeqC
  | 0 => c
  | j+1 => x j

theorem prod_series (x y : SeqC) :
    PowerSeries.mk (prodC x y) = PowerSeries.mk x * PowerSeries.mk y := by
  ext n
  simp only [PowerSeries.coeff_mk,PowerSeries.coeff_mul,prodC,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem mk_inj {x y : SeqC} (h : PowerSeries.mk x = PowerSeries.mk y) : x = y := by
  funext i
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff i) h

theorem prod_comm (x y : SeqC) : prodC x y = prodC y x := by
  apply mk_inj
  rw [prod_series,prod_series,mul_comm]

theorem prod_assoc (x y z : SeqC) : prodC (prodC x y) z = prodC x (prodC y z) := by
  apply mk_inj
  simp only [prod_series,mul_assoc]

theorem prod_swap (x y z : SeqC) : prodC x (prodC y z) = prodC y (prodC x z) := by
  rw [← prod_assoc,prod_comm x y,prod_assoc]

theorem prod_add (x y z : SeqC) :
    prodC x (fun i => y i + z i) = fun n => prodC x y n + prodC x z n := by
  funext n
  simp only [prodC,mul_add,sum_add_distrib]

theorem prod_scale (c : ℂ) (x y : SeqC) :
    prodC x (fun i => c*y i) = fun n => c*prodC x y n := by
  funext n
  simp only [prodC,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem prod_cons (c : ℂ) (x y : SeqC) (n : ℕ) :
    prodC (consC c x) y (n+1) = c*y (n+1) + prodC x y n := by
  unfold prodC
  rw [sum_range_succ']
  simp only [consC,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,add_comm]

theorem prod_null (x y : SeqC) (n : ℕ) :
    prodC (consC 0 x) y n = ∑ i ∈ range n, x i * y (n-(i+1)) := by
  unfold prodC
  rw [sum_range_succ']
  simp only [consC,zero_mul,add_zero]

theorem prod_shift (x y : SeqC) :
    prodC (consC 0 x) y = consC 0 (prodC x y) := by
  funext n
  cases n with
  | zero => simp [prodC,consC]
  | succ n => simp [prod_cons,consC]

theorem prod_congr {x y z w : SeqC} {n : ℕ}
    (hx : ∀ i ≤ n, x i = z i) (hy : ∀ i ≤ n, y i = w i) :
    prodC x y n = prodC z w n := by
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [hx i (by omega),hy _ (Nat.sub_le _ _)]

theorem prod_sum {ι : Type*} (I : Finset ι) (x : SeqC) (y : ι → SeqC) :
    prodC x (fun i => ∑ j ∈ I, y j i) = fun n => ∑ j ∈ I, prodC x (y j) n := by
  funext n
  simp only [prodC,mul_sum]
  exact sum_comm

theorem prod_derivative {x y : ℝ → SeqC} {u v : SeqC} {t : ℝ} {n : ℕ}
    (hx : ∀ i ≤ n, HasDerivAt (fun s => x s i) (u i) t)
    (hy : ∀ i ≤ n, HasDerivAt (fun s => y s i) (v i) t) :
    HasDerivAt (fun s => prodC (x s) (y s) n) (prodC u (y t) n + prodC (x t) v n) t := by
  unfold prodC
  rw [← sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i hi
  have hi' := mem_range.mp hi
  exact (hx i (by omega)).mul (hy (n-i) (Nat.sub_le _ _))

#print axioms prod_series
#print axioms mk_inj
#print axioms prod_comm
#print axioms prod_assoc
#print axioms prod_swap
#print axioms prod_add
#print axioms prod_scale
#print axioms prod_cons
#print axioms prod_null
#print axioms prod_shift
#print axioms prod_congr
#print axioms prod_sum
#print axioms prod_derivative
end Helmholtz.P1S5Flow
end
