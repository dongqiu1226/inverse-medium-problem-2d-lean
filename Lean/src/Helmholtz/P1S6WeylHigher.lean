import Helmholtz.P1S6Quadratic

/-! Lemma 6.3, lines 2513–2555. Class C. All high-order coefficients of the exact commutator polynomial, including the parity and factorial. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : Fin 2 → E) {N : ℝ} {j : ℕ}

omit [FiniteDimensional ℝ E] in
theorem cp_high (hn : 1 ≤ N) (hj : 2 ≤ j) (a : Phase E → ℝ) (x : Phase E) :
    M.cp e (j+1) N a x =
      -(((j+1).factorial:ℝ)⁻¹ * ∑ v : Fin (j+1) → Fin 2, M.monomial e j v N a x) := by
  have h (v : Fin (j+1) → Fin 2) :
      M.cpTerm e (j+1) v N a x = -M.monomial e j v N a x := by
    have hv : 3 ≤ (frequencyWord e v).length := by simp [frequencyWord];omega
    unfold cpTerm contraction monomial
    rw [M.pure_frequency e hn (by omega),kinetic_vanish _ hv,M.pure_position e hn (by omega),
      Pi.zero_apply,Pi.neg_apply]
    ring
  simp only [cp,h,Finset.sum_neg_distrib,mul_neg]

theorem parity_neg (hj : j % 2 = 0) : (-1:ℝ)^(j+1) = -1 := by
  rw [pow_succ,show (-1:ℝ)^j = 1 by
    conv_lhs => arg 2;rw [show j = 2*(j/2) by omega]
    rw [pow_mul];norm_num]
  ring

theorem parity_pos (hj : j % 2 = 1) : (-1:ℝ)^(j+1) = 1 := by
  rw [show j+1 = 2*(j/2+1) by omega,pow_mul]
  norm_num

omit [FiniteDimensional ℝ E] in
theorem commutator_even (hn : 1 ≤ N) (hj : j % 2 = 1) (a : Phase E → ℝ) (x : Phase E) :
    weyl e (j+1) (M.p N) a x - weyl e (j+1) a (M.p N) x = 0 := by
  rw [M.weyl_pc e hn (by omega),M.weyl_cp e hn (by omega),parity_pos hj,one_mul,sub_self]

omit [FiniteDimensional ℝ E] in
theorem commutator_high (hn : 1 ≤ N) (hj : 0 < j) (a : Phase E → ℝ) (x : Phase E) :
    ((-1:ℝ)^(j/2) / 2^(j+1)) *
      (weyl e (j+1) (M.p N) a x - weyl e (j+1) a (M.p N) x) =
      M.D e j N a x := by
  by_cases h : j % 2 = 0
  · rw [M.weyl_pc e hn (by omega),M.weyl_cp e hn (by omega),parity_neg h,
      M.cp_high e hn (by omega),D,weight,if_pos h,pow_succ (2:ℝ)]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hh : j % 2 = 1 := by omega
  rw [M.commutator_even e hn hh,M.D_odd e j hh,mul_zero]

#print axioms cp_high
#print axioms parity_neg
#print axioms parity_pos
#print axioms commutator_even
#print axioms commutator_high
end Model
end Helmholtz.Instability.P1Flow

