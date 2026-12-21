import ArrivalHessian

/-!
Appendix A. Converting tangential positivity on regular layers into
a positive quadratic form on every direction. Normal and tangential
velocities stay separate. D controls the free second derivative of
the actual arrival function on the chosen regular region.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening

def mixed (m f : Plane → ℝ) (x u v : Plane) :=
  fderiv ℝ (fderiv ℝ f) x u v -
    (fderiv ℝ m x u / m x) * fderiv ℝ f x v +
    (inner ℝ u v/2)*fderiv ℝ f x (force m x)

theorem mixed_diag (m f : Plane → ℝ) (x u : Plane) :
    mixed m f x u u = metricHessian m f x u := by
  rw [mixed,metricHessian,real_inner_self_eq_norm_sq]

theorem mixed_expand (m f : Plane → ℝ) (x u v : Plane) (a : ℝ) :
    metricHessian m f x (u + a • v) =
      metricHessian m f x u + a*mixed m f x u v + a*mixed m f x v u +
        a^2 * mixed m f x v v := by
  rw [← mixed_diag,← mixed_diag]
  simp only [mixed,map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,inner_add_right,inner_add_left,
    real_inner_smul_left,real_inner_smul_right]
  ring

def jetCost (C G D : ℝ) := D + 2*C^2*G

theorem form_cost {m f : Plane → ℝ} {C G D : ℝ} (hm : Coefficient m C) {x : Plane}
    (hg : ‖fderiv ℝ f x‖ ≤ G) (hd : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ D)
    (u v : Plane) : |mixed m f x u v| ≤ jetCost C G D*‖u‖*‖v‖ := by
  have hC := hm.cp
  have hG := (norm_nonneg _).trans hg
  have hD := (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans hd
  have hp := hm.pos x
  have first : |fderiv ℝ (fderiv ℝ f) x u v| ≤ D*‖u‖*‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (fderiv ℝ f) x u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ f) x).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (norm_nonneg _))
  have du (w : Plane) : |fderiv ℝ f x w| ≤ G*‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f x).le_opNorm w).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have dm : |fderiv ℝ m x u| ≤ C*‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ m x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hm.grad x) (norm_nonneg _))
  have middle : |(fderiv ℝ m x u / m x)*fderiv ℝ f x v| ≤
      (C*‖u‖*C)*(G*‖v‖) := by
    rw [abs_mul,abs_div,abs_of_pos hp,div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul dm (by simpa only [one_div] using hm.inv x)
      (inv_nonneg.mpr hp.le) (by positivity)) (du v) (abs_nonneg _) (by positivity)
  have last : |inner ℝ u v/2 * fderiv ℝ f x (force m x)| ≤
      (‖u‖*‖v‖/2)*(G*C^2) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (div_le_div_of_nonneg_right (abs_real_inner_le_norm u v) (by norm_num))
      ((du _).trans (mul_le_mul_of_nonneg_left (force_bound hm x) hG)) (abs_nonneg _)
      (by positivity)
  have abs_sub_bound (u v : ℝ) : |u-v| ≤ |u| + |v| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le u (-v)
  unfold mixed
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub_bound _ _).trans (add_le_add first middle)) last).trans ?_)
  unfold jetCost
  linarith [show 0 ≤ C^2*G*‖u‖*‖v‖ by positivity]

def gain (μ D B : ℝ) := 1 + (μ + D + 4*D^2/μ)*B^2

theorem gain_pos {μ D B : ℝ} (hμ : 0 < μ) (hD : 0 ≤ D) : 0 < gain μ D B := by
  unfold gain
  positivity

theorem quadratic_gain {μ D B r s a H : ℝ} (hμ : 0 < μ) (hs : r^2 ≤ 2*s^2+2*B^2*a^2)
    (hh : μ*s^2 ≤ H+2*D*B*r*|a|+D*B^2*a^2) :
    μ/4*r^2 ≤ H + gain μ D B*a^2 := by
  have hy : 2*D*B*r*|a| ≤ μ/4*r^2 + 4*D^2/μ*B^2*a^2 := by
    apply le_of_mul_le_mul_left _ hμ
    have h := sq_nonneg (μ*r/2 - 2*D*B*|a|)
    have he : μ*(4*D^2/μ*B^2*a^2) = 4*D^2*B^2*|a|^2 := by
      rw [sq_abs]
      field_simp
    rw [mul_add,he]
    nlinarith only [h]
  unfold gain
  linarith [mul_le_mul_of_nonneg_left hs hμ.le, sq_nonneg a]

/-- C. A vector v with df(v) = -1 gives a projection onto the
tangential line even when v includes a nonzero tangential component. -/
theorem convex_correction {m f : Plane → ℝ} {x v : Plane} {μ D B : ℝ}
    (hμ : 0 < μ) (hD : 0 ≤ D) (hv : fderiv ℝ f x v = -1) (hb : ‖v‖ ≤ B)
    (ht : ∀ y, fderiv ℝ f x y = 0 → μ*‖y‖^2 ≤ metricHessian m f x y)
    (hm : ∀ y z, |mixed m f x y z| ≤ D*‖y‖*‖z‖) (y : Plane) :
    μ/4*‖y‖^2 ≤ metricHessian m f x y + gain μ D B*(fderiv ℝ f x y)^2 := by
  let a := fderiv ℝ f x y
  let w := y+a • v
  have hB := (norm_nonneg _).trans hb
  have hw : fderiv ℝ f x w = 0 := by simp [w,a,map_add,map_smul,hv]
  have hs : ‖y‖^2 ≤ 2*‖w‖^2 + 2*B^2*a^2 := by
    have h₀ : ‖y‖ ≤ ‖w‖ + |a| *B := by
      have hi := norm_sub_le w (a • v)
      rw [show w-a • v = y by unfold w; abel, norm_smul, Real.norm_eq_abs] at hi
      exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) h₀ 2
    have h₂ := sq_nonneg (‖w‖-|a| *B)
    rw [add_sq, mul_pow, sq_abs] at h₁
    rw [sub_sq, mul_pow, sq_abs] at h₂
    linarith
  refine quadratic_gain hμ hs ((ht w hw).trans ?_)
  unfold w
  rw [mixed_expand]
  have hu : a*mixed m f x y v ≤ |a| *(D*‖y‖*B) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hm _ _).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))) (abs_nonneg _)
  have hu' : a*mixed m f x v y ≤ |a| *(D*B*‖y‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hm _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hD)
        (norm_nonneg _))) (abs_nonneg _)
  have hv' : mixed m f x v v ≤ D*B^2 := by
    rw [sq,← mul_assoc]
    exact (le_abs_self _).trans ((hm _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hb hD) hb (norm_nonneg _) (by positivity)))
  linarith [mul_le_mul_of_nonneg_left hv' (sq_nonneg a)]

#print axioms mixed_diag
#print axioms mixed_expand
#print axioms form_cost
#print axioms gain_pos
#print axioms quadratic_gain
#print axioms convex_correction

end Helmholtz.Concentration.Shortening
end
