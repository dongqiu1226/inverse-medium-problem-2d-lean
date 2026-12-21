import Helmholtz.P1S6TaylorSum
import Helmholtz.P1S6Defect

/-! Lemma 6.3, lines 2513–2555. Class C. Identification of each symbol row after the commutator shift. The power h⁻¹ removes the extra Taylor order. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open Complex

variable (e : Fin 2 → E)

omit [FiniteDimensional ℝ E] in
theorem expand_frozen {a d : Phase E → ℝ} (ha : ContDiff ℝ ∞ a) (hd : ContDiff ℝ ∞ d)
    (r : ℕ) (h b : ℝ) (x : E × E) :
    expand e r h (a ∘ pin b) (d ∘ pin b) x =
      ∑ j ∈ Finset.range r, ((h:ℂ) * scale)^j * (weyl e j a d (pin b x) : ℂ) := by
  simp only [expand,slice_exact e ha hd]

omit [FiniteDimensional ℝ E] in
theorem shift_comm {p a : Phase E → ℝ} (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (s : ℕ) {h : ℝ} (hh : 0 < h) (b : ℝ) (x : E × E) :
    (I/(h:ℂ)) * (expand e (s+1) h (p ∘ pin b) (a ∘ pin b) x -
      expand e (s+1) h (a ∘ pin b) (p ∘ pin b) x) =
      ∑ j ∈ Finset.range s, (h:ℂ)^j * commCoeff e j p a (pin b x) := by
  rw [expand_frozen e hp ha, expand_frozen e ha hp, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ',weyl_zero,weyl_zero,mul_comm (p (pin b x)),
    sub_self,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hh' : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [commCoeff,ofReal_sub,mul_pow,pow_succ (h:ℂ)]
  field_simp

variable (u : OrthonormalBasis (Fin 2) ℝ E)

theorem row_expand (i s : ℕ) (x : Regime) (y : E × E) :
    (I/(x.h:ℂ)) * (expand u (s+1) x.h (input M.p 0 x) (input (M.T lee u i) 0 x) y -
      expand u (s+1) x.h (input (M.T lee u i) 0 x) (input M.p 0 x) y) +
    scale^i * expand u s x.h (input (M.C u i) 0 x) (input M.p 0 x) y =
      ∑ j ∈ Finset.range s, (x.h:ℂ)^j * M.term lee u x.N (pin x.b y) i j := by
  simp only [input,frozenJet,bJet,List.replicate_zero,word]
  rw [shift_comm u (M.p_smooth x.hn) ((M.T_bound lee u i).smooth _ x.hn) s x.hp,
    expand_frozen u ((M.C_bound u i).smooth _ x.hn) (M.p_smooth x.hn),
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [term,pow_add,mul_pow]
  ring


#print axioms expand_frozen
#print axioms shift_comm
#print axioms row_expand
end Model
end Helmholtz.Instability.P1Flow

