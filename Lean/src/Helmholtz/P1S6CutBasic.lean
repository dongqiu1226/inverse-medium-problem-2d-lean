import Helmholtz.P1S6MaskOperator
import Helmholtz.P1S6WeylBounds
import Helmholtz.P1S6Small

/-! Lemma 6.3, lines 2513–2555. Class C. The boundedness of an opposite-order product follows at order one. Quantization of any real-valued order-zero symbol is insensitive to masking to all orders. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open Complex

open Cutoff Filter
open scoped Topology
variable {K : Mask E} {e : Fin 2 → E} {A : Op E F} {P : CompOp E F}
    {w v : E × E → ℝ} {a d : ℕ → Slice E} {t : ℕ → ℝ}

omit [FiniteDimensional ℝ E] in
theorem expanded_op (e : Fin 2 → E) (A : Op E F) (r : ℕ) (h : ℝ) (a d : Slice E) :
    A h (expand e r h a d) =
      ∑ j ∈ Finset.range r, ((h:ℂ)*scale)^j • realOp A h (sliceWeyl e j a d) := by
  have he : expand e r h a d = ∑ j ∈ Finset.range r,
      ((h:ℂ)*scale)^j • toComplex (sliceWeyl e j a d) := by
    funext x
    simp [expand,toComplex,Finset.sum_apply]
  rw [he,map_sum]
  exact Finset.sum_congr rfl (fun j _ => map_smul (A h) _ _)

omit [FiniteDimensional ℝ E] in
theorem product_bounded (h₀ : ZeroEstimate A)
    (h₁ : BilinearSequence w v 1 (defect e A P 1))
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x) (hc : ∀ x, w x*v x=1) :
    BilinearSequence w v 0 (fun h a d => P h a d) := by
  intro t ht hu a d ha hd
  obtain ⟨C,hC⟩ := h₁ t ht hu a d ha hd
  obtain ⟨D,hD⟩ := h₀ t ht hu _ (weyl_bounded e ha hd hw hv hc 0)
  refine ⟨|C|+D,?_⟩
  filter_upwards [hC,hD,hu.eventually (gt_mem_nhds zero_lt_one)] with i hi hj hk
  simp only [defect,expanded_op,Finset.sum_range_one,pow_zero,one_smul,pow_one] at hi
  rw [pow_zero,mul_one]
  have hle : C*t i ≤ |C| :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (ht i).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (le_of_lt hk))
  exact (norm_le_norm_sub_add (P (t i) (a i) (d i)) _).trans (add_le_add (hi.trans hle) hj)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem real_cut (K : Mask E) (A : Op E F) (h : ℝ) (a : Slice E) :
    realOp (cutOp K A) h a = realOp A h (K h a) := by
  change A h (extendMask K h (toComplex a)) = _
  rw [extend_real]
  rfl

omit [FiniteDimensional ℝ E] in
theorem cut_real_small (h₀ : ZeroEstimate A) (hk : Rapid K)
    (ht : ∀ i, 0 < t i) (hu : Tendsto t atTop (𝓝 0))
    (ha : SymbolSequence (fun _ => 1) a) (r : ℕ) :
    Small t r (fun i => realOp A (t i) (a i) - realOp (cutOp K A) (t i) (a i)) := by
  simp only [real_cut,← map_sub]
  apply small_unscale ht
  simp only [← map_smul]
  exact h₀ t ht hu _ (hk _ unit_weight t ht hu a ha r)

omit [FiniteDimensional ℝ E] in
theorem cut_zero (h₀ : ZeroEstimate A) (hk : Rapid K) : ZeroEstimate (cutOp K A) := by
  intro t ht hu a ha
  obtain ⟨C,hC⟩ := h₀ t ht hu a ha
  obtain ⟨D,hD⟩ := cut_real_small h₀ hk ht hu ha 0
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with i hi hj
  rw [pow_zero,mul_one,norm_sub_rev] at hj
  exact (norm_le_norm_sub_add _ _).trans (by rw [add_comm C]; exact add_le_add hj hi)

#print axioms expanded_op
#print axioms product_bounded
#print axioms real_cut
#print axioms cut_real_small
#print axioms cut_zero
end Model
end Helmholtz.Instability.P1Flow

