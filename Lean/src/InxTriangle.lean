import InxHomological

/-!
TeX 2377–2382. Finite triangular convolution, with the order of
noncommuting factors fixed. The summation indices are the two orders
of the effective potential and of the transformed solution.
-/
noncomputable section
open Finset

namespace Helmholtz.Instability.OffAxis
variable {E : Type*} [AddCommGroup E]

theorem triangle (n : ℕ) (F : ℕ → ℕ → E) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), F i j) =
      ∑ k ∈ range (n+1), ∑ i ∈ range (k+1), F i (k-i) := by
  let H (i k : ℕ) := if i ≤ k then F i (k-i) else 0
  calc
    _ = ∑ i ∈ range (n+1), ∑ k ∈ range (n+1), H i k := by
      refine sum_congr rfl ?_
      intro i hi
      have hi' := mem_range.mp hi
      conv_rhs => rw [show n+1 = i+(n-i+1) by omega,sum_range_add]
      have hz : ∑ k ∈ range i, H i k = 0 := by
        refine sum_eq_zero ?_
        intro k hk
        exact if_neg (not_le.mpr (mem_range.mp hk))
      rw [hz,zero_add]
      refine sum_congr rfl ?_
      intro j _
      simp [H]
    _ = ∑ k ∈ range (n+1), ∑ i ∈ range (n+1), H i k := sum_comm
    _ = _ := by
      refine sum_congr rfl ?_
      intro k hk
      have hk' := mem_range.mp hk
      conv_lhs => rw [show n+1 = k+1+(n-k) by omega,sum_range_add]
      have hz : ∑ i ∈ range (n-k), H (k+1+i) k = 0 := by
        refine sum_eq_zero ?_
        intro i _
        exact if_neg (by omega)
      rw [hz,add_zero]
      refine sum_congr rfl ?_
      intro i hi
      exact if_pos (Nat.le_of_lt_succ (mem_range.mp hi))

variable [Module ℂ E]

def force (V : ℕ → Op E) (v : ℕ → E) (j : ℕ) :=
  ∑ i ∈ range (j+1), V (j-i+1) (v i)

def mix (B : ℕ → Op E) (v : ℕ → E) (j : ℕ) :=
  ∑ i ∈ range (j+1), B (j-i) (v i)

theorem row_apply (B V : ℕ → Op E) (j : ℕ) (x : E) :
    row B V j x = ∑ i ∈ range (j+1), B (j-i) (V (i+1) x) := by
  simp only [row,LinearMap.sum_apply,Module.End.mul_apply]

theorem row_cancel (B V : ℕ → Op E) (v : ℕ → E) (n : ℕ) :
    (∑ i ∈ range (n+1), row B V (n-i) (v i)) =
      ∑ k ∈ range (n+1), B (n-k) (force V v k) := by
  simp only [row_apply,force,map_sum]
  rw [triangle n (fun i j ↦ B (n-i-j) (V (j+1) (v i)))]
  refine sum_congr rfl ?_
  intro k _
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  rw [show n-i-(k-i) = n-k by omega]

theorem mix_P (P : Op E) (B : ℕ → Op E) (v : ℕ → E) (n : ℕ)
    (hB : B 0 = 1) (h : B (n+1) (P (v 0)) = 0) :
    P (mix B v (n+1)) =
      (∑ i ∈ range (n+1), bracket P (B (n-i+1)) (v i)) +
      ∑ k ∈ range (n+1), B (n-k) (P (v (k+1))) := by
  have h₁ : P (mix B v (n+1)) =
      (∑ i ∈ range (n+1+1), bracket P (B (n+1-i)) (v i)) +
      ∑ i ∈ range (n+1+1), B (n+1-i) (P (v i)) := by
    rw [mix,map_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    simp [bracket]
  rw [h₁]
  congr 1
  · rw [sum_range_succ,Nat.sub_self]
    have hcomm : bracket P (B 0) (v (n+1)) = 0 := by
      simp [bracket,hB]
    rw [hcomm,add_zero]
    refine sum_congr rfl ?_
    intro i hi
    have hi' := mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega]
  · rw [sum_range_succ',Nat.sub_zero,h,add_zero]
    simp only [Nat.succ_sub_succ_eq_sub]

theorem intertwine {L : Submodule ℂ (Op E)} {Z : ℤ → Op E} {P Q : Op E}
    {X : Submodule ℂ E} {D : ℕ} {B V : ℕ → Op E} (h : Prepared L Z P Q X D B V)
    {v : ℕ → E} {n : ℕ} (hn : n < D)
    (hX : ∀ j ≤ n, v j ∈ X)
    (h₀ : B (n+1) (P (v 0)) = 0)
    (hv : ∀ j ≤ n, P (v (j+1)) = force V v j) :
    P (mix B v (n+1)) = Q (mix B v n) := by
  rw [mix_P P B v n h.1 h₀]
  have hu : (∑ i ∈ range (n+1), bracket P (B (n-i+1)) (v i)) =
      Q (mix B v n) - ∑ i ∈ range (n+1), row B V (n-i) (v i) := by
    rw [mix,map_sum,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i hi
    exact (h.2.2 (n-i) (by omega)).2.2.2 (v i)
      (hX i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [hu,row_cancel]
  have he : (∑ k ∈ range (n+1), B (n-k) (P (v (k+1)))) =
      ∑ k ∈ range (n+1), B (n-k) (force V v k) := by
    refine sum_congr rfl ?_
    intro k hk
    rw [hv k (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [he,sub_add_cancel]

#print axioms triangle
#print axioms row_apply
#print axioms row_cancel
#print axioms mix_P
#print axioms intertwine

end Helmholtz.Instability.OffAxis
end
