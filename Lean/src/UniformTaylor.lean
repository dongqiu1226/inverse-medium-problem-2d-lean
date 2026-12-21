import HamiltonLimit

/- A first-order estimate for C¹,¹ coefficients on the plane. The
Lipschitz constant is unchanged. The converse estimate will also
identify the derivative of the limit of a sequence of media. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

theorem quadraticTaylor {m : Plane → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hm : Differentiable ℝ m)
    (hd : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ δ*‖z-w‖)
    (x y : Plane) :
    |m y-m x-fderiv ℝ m x (y-x)| ≤ δ*‖y-x‖^2 := by
  let G := fun z => m z-fderiv ℝ m x (z-x)
  let D := closedBall x ‖y-x‖
  have hh (z : Plane) : HasFDerivAt G (fderiv ℝ m z-fderiv ℝ m x) z := by
    have hl := (fderiv ℝ m x).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x)
    have hd := (hm z).hasFDerivAt.sub hl
    simp only [Function.comp_def,ContinuousLinearMap.comp_id] at hd
    exact hd
  have hf (z : Plane) (_ : z ∈ D) : DifferentiableAt ℝ G z :=
    (hh z).differentiableAt
  have hb (z : Plane) (hz : z ∈ D) : ‖fderiv ℝ G z‖ ≤ δ*‖y-x‖ := by
    rw [(hh z).fderiv]
    have ht : dist z x ≤ ‖y-x‖ := hz
    rw [dist_eq_norm] at ht
    exact (hd z x).trans (mul_le_mul_of_nonneg_left ht hδ)
  have hx : x ∈ D := mem_closedBall_self (norm_nonneg _)
  have hy : y ∈ D := by simp [D,mem_closedBall,dist_eq_norm]
  have hi := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le hf hb hx hy
  simp only [G,sub_self,map_zero,sub_zero,Real.norm_eq_abs] at hi
  rw [sub_right_comm]
  exact hi.trans_eq (by ring)

#print axioms quadraticTaylor
end Helmholtz.Concentration.Virial
end
