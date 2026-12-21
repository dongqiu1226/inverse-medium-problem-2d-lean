import Helmholtz.P1S4TripleCost

/-! Lemma 4.7, C. All three factors can be replaced at once.
The exponent of the polynomial loss is explicit, so the order
of the insertion error can be chosen before integration. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Nontrapping Helmholtz.P1S4Integral Helmholtz.P1S4Triple
namespace Helmholtz.P1S4Actual

variable {L N L' N' q v : Field} {K K' : Kernel} {U G : ℝ}

theorem term_error (hu : 0 ≤ U) (hg : 0 ≤ G)
    (h : KernelBounds L N K U) (h' : KernelBounds L' N' K' U)
    (hq : Integrable q) (hv : Integrable v)
    (h₁ : ∀ z, ‖L z-L' z‖ ≤ G) (h₂ : ∀ y, ‖N y-N' y‖ ≤ G)
    (h₃ : ∀ z y, ‖K z y-K' z y‖ ≤ G) :
    ‖term L N K q v - term L' N' K' q v‖ ≤
      3*U^2*G*((∫ z, ‖q z‖)*(∫ y, ‖v y‖)) := by
  have hi := product_int hu h hq hv
  have hj := product_int hu h' hq hv
  rw [(product_rep L N K q v).trans (integral_prod_symm _ hi).symm,
    (product_rep L' N' K' q v).trans (integral_prod_symm _ hj).symm,
    ← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((hq.norm.mul_prod hv.norm).const_mul (3*U^2*G)) ?_).trans_eq ?_
  swap
  · rw [integral_const_mul,integral_prod_mul (fun z => ‖q z‖) (fun y => ‖v y‖)]
  filter_upwards with ⟨z,y⟩
  change ‖product L N K q v z y - product L' N' K' q v z y‖ ≤
    3*U^2*G*(‖q z‖*‖v y‖)
  rw [product,product,← sub_mul,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (three_error hu hg (h.right y) (h.middle z y)
    (h'.left z) (h'.right y) (h₁ z) (h₂ y) (h₃ z y)) (by positivity)

#print axioms term_error
end Helmholtz.P1S4Actual
end
