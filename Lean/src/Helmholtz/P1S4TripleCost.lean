import Helmholtz.P1S4Triple

/-! Lemma 4.7, C. Stability of the double integral with three
kernel factors. The only norms on the two test multipliers are
their spatial L¹ norms. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Nontrapping Helmholtz.P1S4Integral Helmholtz.P1S4Triple
namespace Helmholtz.P1S4Actual

variable {L N L' N' q v : Field} {K K' : Kernel} {U G : ℝ}

def product (L N : Field) (K : Kernel) (q v : Field) (z y : Plane) :=
  L z * N y * K z y * (q z * v y)

theorem product_rep (L N : Field) (K : Kernel) (q v : Field) :
    term L N K q v = ∫ y, ∫ z, product L N K q v z y := by
  unfold term
  simp_rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with z
  unfold product
  ring

theorem product_int (hu : 0 ≤ U) (h : KernelBounds L N K U)
    (hq : Integrable q) (hv : Integrable v) :
    Integrable (Function.uncurry (product L N K q v))
      ((volume : Measure Plane).prod volume) := by
  refine ((hq.norm.mul_prod hv.norm).const_mul (U^3)).mono' ?_ ?_
  · exact ((h.measL.aestronglyMeasurable.comp_fst.mul
      h.measN.aestronglyMeasurable.comp_snd).mul h.measK.aestronglyMeasurable).mul
      (hq.aestronglyMeasurable.comp_fst.mul hv.aestronglyMeasurable.comp_snd)
  filter_upwards with ⟨z,y⟩
  change ‖product L N K q v z y‖ ≤ U^3 * (‖q z‖ * ‖v y‖)
  rw [product,norm_mul,norm_mul,norm_mul,norm_mul,show U^3 = U*U*U by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul (h.left z) (h.right y) (norm_nonneg _) hu)
    (h.middle z y) (norm_nonneg _) (by positivity)) (by positivity)

theorem three_error {a b c x y z : ℂ} (hu : 0 ≤ U) (hg : 0 ≤ G)
    (hb : ‖b‖ ≤ U) (hc : ‖c‖ ≤ U) (hx : ‖x‖ ≤ U) (hy : ‖y‖ ≤ U)
    (h₁ : ‖a-x‖ ≤ G) (h₂ : ‖b-y‖ ≤ G) (h₃ : ‖c-z‖ ≤ G) :
    ‖a*b*c-x*y*z‖ ≤ 3*U^2*G := by
  rw [show a*b*c-x*y*z = (a-x)*b*c+x*(b-y)*c+x*y*(c-z) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul]
  have h₄ := mul_le_mul (mul_le_mul h₁ hb (norm_nonneg _) hg) hc (norm_nonneg _)
    (show 0 ≤ G*U by positivity)
  have h₅ := mul_le_mul (mul_le_mul hx h₂ (norm_nonneg _) hu) hc (norm_nonneg _)
    (show 0 ≤ U*G by positivity)
  have h₆ := mul_le_mul (mul_le_mul hx hy (norm_nonneg _) hu) h₃ (norm_nonneg _)
    (show 0 ≤ U*U by positivity)
  exact (add_le_add (add_le_add h₄ h₅) h₆).trans_eq (by ring)

#print axioms product_rep
#print axioms product_int
#print axioms three_error
end Helmholtz.P1S4Actual
end
