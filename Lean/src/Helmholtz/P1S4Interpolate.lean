import Helmholtz.P1S4ZeroRapid

/-! Lemma 4.2, lines 895–898, C. Elementary derivative interpolation
on the full Euclidean space. Rapid uniform decay and a polynomial
bound on two more derivatives imply rapid decay of the first derivative. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.Data Helmholtz.Interfaces
open scoped ContDiff
namespace Helmholtz.P1S4Mean

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem difference {f : E → F} (hf : Differentiable ℝ f)
    {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ u v, ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ D*‖u-v‖) (x y : E) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ D*‖y-x‖*‖y-x‖ := by
  let S := closedBall x ‖y-x‖
  have hs : Convex ℝ S := convex_closedBall _ _
  have hx : x ∈ S := mem_closedBall_self (norm_nonneg _)
  have hy : y ∈ S := by rw [mem_closedBall,dist_eq_norm]
  refine hs.norm_image_sub_le_of_norm_fderiv_le' (fun u _ => hf u) ?_ hx hy
  intro u hu
  have h := hb u x
  rw [mem_closedBall,dist_eq_norm] at hu
  exact h.trans (mul_le_mul_of_nonneg_left hu hd)

theorem interpolation {f : E → F} (hf : Differentiable ℝ f)
    {D A t : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ A)
    (ht : 0 < t) (hb : ∀ u v, ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ D*‖u-v‖) (h₀ : ∀ x, ‖f x‖ ≤ A)
    (x : E) : ‖fderiv ℝ f x‖ ≤ D*t + 2*A/t := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + t • v
  have he : y-x = t • v := add_sub_cancel_left _ _
  have hh := difference hf hd hb x y
  rw [he,map_smul,norm_smul,Real.norm_of_nonneg ht.le,hv,mul_one] at hh
  have h₁ := norm_le_norm_sub_add (t • (fderiv ℝ f x v)) (f y-f x)
  rw [norm_sub_rev (t • _),norm_smul,Real.norm_of_nonneg ht.le] at h₁
  have h₂ := (norm_sub_le (f y) (f x)).trans (add_le_add (h₀ y) (h₀ x))
  apply le_of_mul_le_mul_left _ ht
  exact h₁.trans ((add_le_add hh h₂).trans_eq (by field_simp; ring))

#print axioms difference
#print axioms interpolation
end Helmholtz.P1S4Mean
end
