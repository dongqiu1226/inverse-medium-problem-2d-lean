import Helmholtz.P1S5Polynomial

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Cauchy multiplication of two Taylor expansions at an angular
increment with zero constant coefficient. The discarded terms have
total angular degree greater than J.
-/
noncomputable section
namespace Helmholtz.P1S5Taylor
open Polynomial Helmholtz.Concentration Helmholtz.P1Flow
set_option maxHeartbeats 1300000

variable {J N M : ℕ} {a : ℕ → ℂ}

theorem Same.trim (f : ℕ → ℂ[X]) (hn : N ≤ M)
    (hz : ∀ n, N < n → n ≤ M → Same J (f n) 0) :
    Same J (∑ n ∈ Finset.range (M+1), f n) (∑ n ∈ Finset.range (N+1), f n) := by
  intro j hj
  rw [Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro n h₁ h₂
  simp only [Finset.mem_range] at h₁ h₂
  rw [hz n (by omega) (by omega) j hj,coeff_zero]

theorem Same.compose {F G : ℕ → ℂ[X]} (h : ∀ n ≤ J, Same J (F n) (G n)) :
    Same J (P1Flow.compose J F (correction J a)) (P1Flow.compose J G (correction J a)) := by
  apply Same.sum
  intro i hi
  exact (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).mul (.refl _)

def cauchy (F G : ℕ → ℂ[X]) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), F i * G (n-i)

theorem compose_mul (J : ℕ) (a : ℕ → ℂ) (F G : ℕ → ℂ[X]) :
    Same J (compose J F (correction J a) * compose J G (correction J a))
      (compose J (cauchy F G) (correction J a)) := by
  let u := correction J a
  let f := fun i j => F i * G j * u^(i+j)
  have he : compose J F u * compose J G u =
      ∑ i ∈ Finset.range (J+1), ∑ j ∈ Finset.range (J+1), f i j := by
    simp only [compose,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold f
    rw [pow_add]
    ring
  have ht : compose J (cauchy F G) u =
      ∑ i ∈ Finset.range (J+1), ∑ j ∈ Finset.range (J-i+1), f i j := by
    rw [triangle]
    simp only [compose,cauchy,Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i hi => ?_
    unfold f
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [he,ht]
  apply Same.sum
  intro i hi
  replace hi := Finset.mem_range.mp hi
  apply Same.trim (f i) (by omega)
  intro j hj _
  exact (angle_vanish J a (by omega : J < i+j)).zero_mul _

theorem compose_shorten (h : J ≤ N) (F : ℕ → ℂ[X]) (a : ℕ → ℂ) :
    Same J (compose N F (correction J a)) (compose J F (correction J a)) := by
  apply Same.trim _ h
  intro n hn _
  exact (angle_vanish J a hn).zero_mul _

theorem choose_factorial {i n : ℕ} (hi : i ≤ n) (x y : ℂ) :
    (n.choose i:ℂ)*x*y / (n.factorial:ℂ) =
      (x/(i.factorial:ℂ))*(y/((n-i).factorial:ℂ)) := by
  have he : (n.choose i:ℂ)*(i.factorial:ℂ)*((n-i).factorial:ℂ) = (n.factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hh : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hk : ((n-i).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  linear_combination x*y*he

#print axioms Same.trim
#print axioms Same.compose
#print axioms compose_mul
#print axioms compose_shorten
#print axioms choose_factorial
end Helmholtz.P1S5Taylor
end
