import CnPunctured

/-!
Appendix A, lines 2819–2822. The metric enters the annular mixed form and central bowl only through its force at one point. These versions use no derivative Lipschitz bound.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace


theorem log_pair {m : Fn} {C : ℝ} (hm : Bounds m C) (x u : Plane) :
    |fderiv ℝ m x u / m x| ≤ C^2*‖u‖ := by
  have he : fderiv ℝ m x u / m x = inner ℝ u (force m x) := by
    rw [force_inner]
    ring
  rw [he,mul_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hm.force_bound x) (norm_nonneg _))

theorem rough_form_cost {m f : Plane → ℝ} {C G D : ℝ} (hm : Bounds m C) {x : Plane}
    (hg : ‖fderiv ℝ f x‖ ≤ G) (hd : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ D)
    (u v : Plane) : |mixed m f x u v| ≤ jetCost C G D*‖u‖*‖v‖ := by
  have hC := hm.cp
  have hG := (norm_nonneg _).trans hg
  have hD := (fderiv ℝ (fderiv ℝ f) x).opNorm_nonneg.trans hd
  have first : |fderiv ℝ (fderiv ℝ f) x u v| ≤ D*‖u‖*‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (fderiv ℝ f) x u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ f) x).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (norm_nonneg _))
  have du (w : Plane) : |fderiv ℝ f x w| ≤ G*‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f x).le_opNorm w).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have middle : |(fderiv ℝ m x u / m x)*fderiv ℝ f x v| ≤
      (C^2*‖u‖)*(G*‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul (log_pair hm x u) (du v) (abs_nonneg _) (by positivity)
  have last : |inner ℝ u v/2 * fderiv ℝ f x (force m x)| ≤
      (‖u‖*‖v‖/2)*(G*C^2) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (div_le_div_of_nonneg_right (abs_real_inner_le_norm u v) (by norm_num))
      ((du _).trans (mul_le_mul_of_nonneg_left (hm.force_bound x) hG)) (abs_nonneg _)
      (by positivity)
  have abs_sub_bound (u v : ℝ) : |u-v| ≤ |u| + |v| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le u (-v)
  unfold mixed
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub_bound _ _).trans (add_le_add first middle)) last).trans ?_)
  unfold jetCost
  linarith [show 0 ≤ C^2*G*‖u‖*‖v‖ by positivity]

theorem rough_bowl_error {m : Fn} {C a : ℝ} (hm : Bounds m C) (ha : 0 < a)
    (p : Plane) (b : ℝ) (x y : Plane) :
    |metricHessian m (bowl p a b) x y - 2*a*‖y‖^2| ≤ 3*a*C^2*‖x-p‖*‖y‖^2 := by
  have hC := hm.cp
  have h₀ := log_pair hm x y
  have h₁ : |fderiv ℝ m x y/m x*(2*a*inner ℝ (x-p) y)| ≤
      C^2*‖y‖*(2*a*(‖x-p‖*‖y‖)) := by
    rw [abs_mul,abs_mul (2*a),abs_of_pos (by positivity : 0 < 2*a)]
    exact mul_le_mul h₀ (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
      (by positivity)) (by positivity) (by positivity)
  have h₂ : |‖y‖^2/2*(2*a*inner ℝ (x-p) (force m x))| ≤
      ‖y‖^2/2*(2*a*(‖x-p‖*C^2)) := by
    rw [abs_mul,abs_mul (2*a),abs_of_pos (by positivity : 0 < 2*a),
      abs_of_nonneg (by positivity : 0 ≤ ‖y‖^2/2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hm.force_bound x) (norm_nonneg _))) (by positivity))
      (by positivity)
  rw [bowl_metric,show ∀ u v w : ℝ, u-v+w-u = -v+w by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem rough_bowl_positive {m : Fn} {C a : ℝ} (hm : Bounds m C) (ha : 0 < a)
    (p : Plane) (b : ℝ) {x : Plane} (hx : ‖x-p‖ ≤ centerRadius C) :
    Positive m (bowl p a b) a x := by
  refine ⟨bowl_twice _ _ _ _,?_⟩
  intro y
  have hc := hm.cp
  have h₀ := (le_div_iff₀ (by positivity : 0 < 3*C^2)).mp hx
  have h₁ := (abs_le.mp (rough_bowl_error hm ha p b x y)).1
  linarith [mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ a*‖y‖^2)]


#print axioms log_pair
#print axioms rough_form_cost
#print axioms rough_bowl_error
#print axioms rough_bowl_positive

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
