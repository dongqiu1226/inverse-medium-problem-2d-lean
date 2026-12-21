import BlendHessian

/-!
Appendix A. A uniformly strictly convex inner function in a disk
around an arbitrary point. No smallness of the full coefficient
perturbation is required; the radius is chosen from its bounds.
-/
noncomputable section
open Filter Set
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

def bowl (p : Plane) (a b : ℝ) (x : Plane) := b + a*‖x-p‖^2

theorem bowl_diff (p : Plane) (a b : ℝ) : Differentiable ℝ (bowl p a b) := by
  have hu : Differentiable ℝ (fun x : Plane => x-p) := differentiable_id.sub_const p
  have hs : Differentiable ℝ (fun x : Plane => inner ℝ (x-p) (x-p)) := hu.inner ℝ hu
  simp only [real_inner_self_eq_norm_sq] at hs
  exact (differentiable_const b).add (hs.const_mul a)

theorem bowl_first (p : Plane) (a b : ℝ) (x : Plane) :
    fderiv ℝ (bowl p a b) x = (2*a) • innerSL ℝ (x-p) := by
  ext y
  have hd : HasDerivAt (fun t : ℝ => x+t • y-p) y 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x).sub_const p
  have he := (line_at _ (bowl_diff p a b x) y).unique
    (((velocity_square hd).const_mul a).const_add b)
  rw [he]
  change _ = 2*a*inner ℝ (x-p) y
  simp only [zero_smul,add_zero]
  ring

theorem bowl_second (p : Plane) (a b : ℝ) (x : Plane) :
    HasFDerivAt (fderiv ℝ (bowl p a b)) ((2*a) • innerSL ℝ) x := by
  rw [show fderiv ℝ (bowl p a b) = (fun x => (2*a) • innerSL ℝ (x-p)) from
    funext (bowl_first p a b)]
  have he := (innerSL ℝ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
  simpa only [ContinuousLinearMap.comp_id] using! he.const_smul (2*a)

theorem bowl_twice (p : Plane) (a b : ℝ) (x : Plane) : TwiceAt (bowl p a b) x :=
  ⟨Eventually.of_forall (bowl_diff p a b),(bowl_second p a b x).differentiableAt⟩

theorem bowl_metric (m : Fn) (p : Plane) (a b : ℝ) (x y : Plane) :
    metricHessian m (bowl p a b) x y = 2*a*‖y‖^2 -
      fderiv ℝ m x y/m x*(2*a*inner ℝ (x-p) y) +
      ‖y‖^2/2*(2*a*inner ℝ (x-p) (force m x)) := by
  rw [metricHessian,(bowl_second p a b x).fderiv,bowl_first]
  change 2*a*inner ℝ y y - _ + _ = _
  rw [real_inner_self_eq_norm_sq] <;> rfl

theorem bowl_error {m : Fn} {C a : ℝ} (hm : Coefficient m C) (ha : 0 < a)
    (p : Plane) (b : ℝ) (x y : Plane) :
    |metricHessian m (bowl p a b) x y - 2*a*‖y‖^2| ≤ 3*a*C^2*‖x-p‖*‖y‖^2 := by
  have hC := hm.cp
  have hp := hm.pos x
  have h₀ : |fderiv ℝ m x y/m x| ≤ C^2*‖y‖ := by
    rw [abs_div,abs_of_pos hp,← Real.norm_eq_abs,div_eq_mul_inv]
    have hy := ((fderiv ℝ m x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hm.grad x) (norm_nonneg _))
    exact (mul_le_mul hy (by simpa only [one_div] using hm.inv x)
      (inv_nonneg.mpr hp.le) (by positivity)).trans_eq (by ring)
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
        (mul_le_mul_of_nonneg_left (force_bound hm x) (norm_nonneg _))) (by positivity))
      (by positivity)
  rw [bowl_metric,show ∀ u v w : ℝ, u-v+w-u = -v+w by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

def centerRadius (C : ℝ) := 1/(3*C^2)

theorem centerRadius_pos {C : ℝ} (hC : 0 < C) : 0 < centerRadius C := by
  unfold centerRadius
  positivity

theorem bowl_positive {m : Fn} {C a : ℝ} (hm : Coefficient m C) (ha : 0 < a)
    (p : Plane) (b : ℝ) {x : Plane} (hx : ‖x-p‖ ≤ centerRadius C) :
    Positive m (bowl p a b) a x := by
  refine ⟨bowl_twice _ _ _ _,?_⟩
  intro y
  have hc := hm.cp
  have h₀ := (le_div_iff₀ (by positivity : 0 < 3*C^2)).mp hx
  have h₁ := (abs_le.mp (bowl_error hm ha p b x y)).1
  linarith [mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ a*‖y‖^2)]

#print axioms bowl_diff
#print axioms bowl_first
#print axioms bowl_second
#print axioms bowl_twice
#print axioms bowl_metric
#print axioms bowl_error
#print axioms centerRadius_pos
#print axioms bowl_positive

end Helmholtz.Concentration.Shortening.Rounding
end
