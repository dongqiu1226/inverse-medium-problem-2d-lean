import CnMeanNodes

/-!
Proposition 3.3. Compute the complete product of distances to the other
N nodes. In particular this retains both factorials at an interior node;
using only the minimal pairwise spacing would lose an extra N log N.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
namespace Helmholtz.Direct.Interpolation


open Finset

def others (N j : ℕ) := (range (N+1)).erase j

theorem member {i N j : ℕ} : i ∈ others N j ↔ i ≠ j ∧ i ≤ N := by
  simp [others,Nat.lt_succ_iff]

theorem count_others {j N : ℕ} (hj : j ≤ N) : (others N j).card = N := by
  rw [others,card_erase_of_mem (show j ∈ range (N+1) by simp [hj]),card_range]
  omega

theorem apart_pos {i j : ℕ} (hi : i ≠ j) : 0 < apart i j := by
  unfold apart
  omega

theorem top_product (j : ℕ) :
    (∏ i ∈ others j j, apart i j) = j.factorial := by
  have he : others j j = range j := by
    ext i
    rw [member,Finset.mem_range]
    omega
  rw [he,← prod_range_reflect (fun i ↦ apart i j) j]
  have hh : (∏ i ∈ range j, apart (j-1-i) j) = ∏ i ∈ range j, (i+1) := by
    refine prod_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    unfold apart
    omega
  rw [hh,Nat.factorial_eq_prod_range_add_one]

theorem spacing_product {j N : ℕ} (hj : j ≤ N) :
    (∏ i ∈ others N j, apart i j) = j.factorial*(N-j).factorial := by
  induction N,hj using Nat.le_induction with
  | base => simp [top_product]
  | succ n hn ih =>
    have he : others (n+1) j = insert (n+1) (others n j) := by
      ext i
      rw [member,Finset.mem_insert,member]
      omega
    have hs : n+1 ∉ others n j := by rw [member]; omega
    have hh : apart (n+1) j = n-j+1 := by unfold apart; omega
    rw [he,prod_insert hs,ih,hh,show n+1-j = n-j+1 by omega,Nat.factorial_succ]
    ring

theorem split_factorial {j N : ℕ} (hj : j ≤ N) :
    (N.factorial:ℝ) ≤ (2:ℝ)^N * (j.factorial:ℝ) * ((N-j).factorial:ℝ) := by
  have he : N.factorial ≤ 2^N*j.factorial*(N-j).factorial := by
    calc
      _ = N.choose j*j.factorial*(N-j).factorial :=
        (Nat.choose_mul_factorial_mul_factorial hj).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  exact_mod_cast he

theorem product_lower {X : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {N j : ℕ} (hj : j ≤ N)
    (hh : ∀ i ≤ N, ∀ l ≤ N, i ≠ l → ρ*(apart i l:ℝ) ≤ |X i-X l|) :
    ρ^N*(j.factorial:ℝ)*((N-j).factorial:ℝ) ≤
      ∏ i ∈ others N j, |X j-X i| := by
  have he : ρ^N*(j.factorial:ℝ)*((N-j).factorial:ℝ) =
      ∏ i ∈ others N j, ρ*(apart i j:ℝ) := by
    rw [prod_mul_distrib,prod_const,count_others hj,← Nat.cast_prod,spacing_product hj,
      Nat.cast_mul,mul_assoc]
  rw [he]
  apply prod_le_prod (fun _ _ ↦ by positivity)
  intro i hi
  rw [abs_sub_comm]
  exact hh i (member.mp hi).2 j hj (member.mp hi).1

#print axioms member
#print axioms count_others
#print axioms apart_pos
#print axioms top_product
#print axioms spacing_product
#print axioms split_factorial
#print axioms product_lower

end Helmholtz.Direct.Interpolation
end
