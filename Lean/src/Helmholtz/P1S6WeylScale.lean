import Helmholtz.P1S6WeylBracket

/-! Lemma 6.3, lines 2513–2555. Class C. Exact powers of i in the Weyl commutator i[P,T]/h. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Complex

def scale : ℂ := (2*I)⁻¹

theorem scale_one : I * scale = (2:ℂ)⁻¹ := by
  unfold scale
  rw [mul_inv, mul_left_comm, mul_inv_cancel₀ I_ne_zero, mul_one]

theorem scale_two : scale^2 = (-1:ℂ)/(2:ℂ)^2 := by
  unfold scale
  rw [inv_pow,mul_pow,I_sq,mul_inv]
  ring

theorem scale_even {j : ℕ} (hj : j % 2 = 0) :
    I * scale^(j+1) = (((-1:ℝ)^(j/2) / 2^(j+1) : ℝ) : ℂ) := by
  rw [pow_succ',← mul_assoc,scale_one]
  have h : scale^j = (scale^2)^(j/2) := by rw [← pow_mul];congr 1;omega
  rw [h,scale_two,div_pow,← pow_mul,show 2*(j/2) = j by omega]
  push_cast
  rw [pow_succ (2:ℂ)]
  field_simp

def commCoeff (e : Fin 2 → E) (j : ℕ) (p a : Phase E → ℝ) (x : Phase E) : ℂ :=
  I * scale^(j+1) * ((weyl e (j+1) p a x - weyl e (j+1) a p x : ℝ) : ℂ)

variable (e : OrthonormalBasis (Fin 2) ℝ E) {N : ℝ}

theorem leading_complex (hn : 1 ≤ N) (b : ℝ) (x : E × E) {a : Phase E → ℝ}
    (ha : Differentiable ℝ a) :
    commCoeff e 0 (M.p N) a (pin b x) = (M.H N b a x : ℂ) := by
  unfold commCoeff
  rw [pow_one,scale_one,← M.weyl_bracket e hn b x ha]
  push_cast
  ring

omit [FiniteDimensional ℝ E] in
theorem higher_complex (hn : 1 ≤ N) (a : Phase E → ℝ) (x : Phase E) {j : ℕ} (hj : 0 < j) :
    commCoeff e j (M.p N) a x = (M.D e j N a x : ℂ) := by
  unfold commCoeff
  by_cases hp : j % 2 = 0
  · rw [scale_even hp,← Complex.ofReal_mul,M.commutator_high e hn hj]
  have hh : j % 2 = 1 := by omega
  rw [M.commutator_even e hn hh,M.D_odd e j hh,Complex.ofReal_zero,mul_zero]

#print axioms scale
#print axioms scale_one
#print axioms scale_two
#print axioms scale_even
#print axioms commCoeff
#print axioms leading_complex
#print axioms higher_complex
end Model
end Helmholtz.Instability.P1Flow

