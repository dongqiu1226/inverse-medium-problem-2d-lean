import Helmholtz.P1S6WeylTerms

/-! Lemma 6.3, lines 2513–2555. Class C. Exact coefficients for c # p and p # c in the full Weyl exponential. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : Fin 2 → E) {n : ℕ} {N : ℝ}

theorem transpose_twice (s : Fin n → Bool) : transpose (transpose s) = s := by
  funext i
  simp [transpose]

omit [FiniteDimensional ℝ E] in
theorem weyl_cp (hn : 1 ≤ N) (hj : 0 < n) (a : Phase E → ℝ) (x : Phase E) :
    weyl e n a (M.p N) x = M.cp e n N a x := by
  unfold weyl cp
  apply congrArg (fun t => (n.factorial:ℝ)⁻¹ * t)
  apply Finset.sum_congr rfl
  intro v _
  rw [pure_sum hj _ ?_,true_term,false_term]
  · rfl
  intro s ht hf
  have h₁ : transpose s ≠ fun _ => true := by
    intro h
    apply hf
    rw [← transpose_twice s,h]
    rfl
  have h₂ : transpose s ≠ fun _ => false := by
    intro h
    apply ht
    rw [← transpose_twice s,h]
    rfl
  rw [orderedTerm,M.mixed_p e hn _ v h₁ h₂,Pi.zero_apply,mul_zero]

omit [FiniteDimensional ℝ E] in
theorem weyl_pc (hn : 1 ≤ N) (hj : 0 < n) (a : Phase E → ℝ) (x : Phase E) :
    weyl e n (M.p N) a x = (-1:ℝ)^n * M.cp e n N a x := by
  unfold weyl cp
  rw [mul_left_comm ((-1:ℝ)^n)]
  apply congrArg (fun t => (n.factorial:ℝ)⁻¹ * t)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [pure_sum hj _ ?_,true_term,false_term]
  · unfold cpTerm contraction
    have hsg : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow];norm_num
    rw [mul_add,← mul_assoc ((-1:ℝ)^n) ((-1:ℝ)^n),hsg]
    ring
  intro s ht hf
  rw [orderedTerm,M.mixed_p e hn _ v ht hf,Pi.zero_apply,mul_zero,zero_mul]

omit [FiniteDimensional ℝ E] in
theorem weyl_zero (a d : Phase E → ℝ) (x : Phase E) :
    weyl e 0 a d x = a x * d x := by
  simp [weyl,orderedTerm,dirs,polarity,word]

#print axioms transpose_twice
#print axioms weyl_cp
#print axioms weyl_pc
#print axioms weyl_zero
end Model
end Helmholtz.Instability.P1Flow

