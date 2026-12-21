import Helmholtz.P1S5Cauchy

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Each row stores raw angular derivatives at one power of λ.
After division by factorials, substitution of the moving angle
preserves the product and the Leibniz rule.
-/
noncomputable section
namespace Helmholtz.P1S5Taylor
open Polynomial Helmholtz.Concentration Helmholtz.P1Flow
set_option maxHeartbeats 1400000

abbrev Rows := ℕ → ℕ → ℂ

def multiply (f g : Rows) (n r : ℕ) :=
  ∑ i ∈ Finset.range (n+1), ∑ l ∈ Finset.range (r+1),
    (r.choose l:ℂ) * f i l * g (n-i) (r-l)

def evaluate (J : ℕ) (a : ℕ → ℂ) (f : Rows) :=
  compose J (taylor J f) (correction J a)

variable {J : ℕ} {f g : Rows}

theorem evaluate_coeff {j : ℕ} (hj : j ≤ J) (a : ℕ → ℂ) (f : Rows) :
    (evaluate J a f).coeff j =
      ∑ i ∈ Finset.range (j+1), ∑ l ∈ Finset.range (j-i+1),
        f i l / (l.factorial:ℂ) * ((correction J a)^l).coeff (j-i) := by
  rw [evaluate,compose_coeff hj]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun l _ => ?_
  replace hi := Finset.mem_range.mp hi
  rw [taylor_coeff (by omega : i ≤ J)]

theorem evaluate_congr (a : ℕ → ℂ) (h : ∀ i l, i+l ≤ J → f i l = g i l) :
    Same J (evaluate J a f) (evaluate J a g) := by
  intro j hj
  rw [evaluate_coeff hj,evaluate_coeff hj]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun l hl => ?_
  simp only [Finset.mem_range] at hi hl
  rw [h i l (by omega)]

theorem evaluate_product (J : ℕ) (a : ℕ → ℂ) (f g : Rows) :
    Same J (evaluate J a (multiply f g)) (evaluate J a f * evaluate J a g) := by
  refine Same.trans ?_ (compose_mul J a (taylor J f) (taylor J g)).symm
  apply Same.compose
  intro r _ n hn
  rw [taylor_coeff hn,multiply,cauchy,Polynomial.finsetSum_coeff]
  simp only [Finset.sum_div,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hl hi
  rw [taylor_coeff (by omega : i ≤ J),taylor_coeff (by omega : n-i ≤ J),
    choose_factorial (by omega : l ≤ r)]

theorem evaluate_sub (J : ℕ) (a : ℕ → ℂ) (f g : Rows) :
    evaluate J a (f-g) = evaluate J a f - evaluate J a g := by
  simp only [evaluate,compose,P1Flow.taylor,Pi.sub_apply,sub_div,map_sub,sub_mul,
    Finset.sum_sub_distrib]

theorem evaluate_add (J : ℕ) (a : ℕ → ℂ) (f g : Rows) :
    evaluate J a (f+g) = evaluate J a f + evaluate J a g := by
  simp only [evaluate,compose,P1Flow.taylor,Pi.add_apply,add_div,map_add,add_mul,
    Finset.sum_add_distrib]

theorem evaluate_sum {ι : Type*} (J : ℕ) (a : ℕ → ℂ) (S : Finset ι) (f : ι → Rows) :
    evaluate J a (∑ i ∈ S, f i) = ∑ i ∈ S, evaluate J a (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [evaluate,compose,P1Flow.taylor]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,evaluate_add,ih]

theorem evaluate_scale (J : ℕ) (a : ℕ → ℂ) (c : ℂ) (f : Rows) :
    evaluate J a (fun i l => c*f i l) = C c * evaluate J a f := by
  simp only [evaluate,compose,P1Flow.taylor,mul_div_assoc,map_mul,mul_assoc,← Finset.mul_sum]

#print axioms evaluate_coeff
#print axioms evaluate_congr
#print axioms evaluate_product
#print axioms evaluate_sub
#print axioms evaluate_add
#print axioms evaluate_sum
#print axioms evaluate_scale
end Helmholtz.P1S5Taylor
end
