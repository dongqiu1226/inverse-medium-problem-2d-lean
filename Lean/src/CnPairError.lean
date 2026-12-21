import CnSegment

/-!
Appendix A, lines 2689–2693. Subtract the actual two Hamilton equations. Position velocity is Lipschitz using only the metric and its first derivative, while the momentum equation uses a line integral of the smoothed Hessian.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

open Coarse

theorem line_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Plane → E} (hd : ContDiff ℝ 1 f)
    {F : Fn} (hc : Continuous F) (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ F x)
    (x y : Plane) :
    ‖f y-f x‖ ≤ (∫ θ in (0:ℝ)..1, F (mix x y θ))*‖y-x‖ := by
  let H := fun θ ↦ fderiv ℝ f (mix x y θ) (y-x)
  have hu : Continuous (mix x y) := continuous_const.add (continuous_id.smul continuous_const)
  have hh : Continuous H := ((hd.continuous_fderiv one_ne_zero).comp hu).clm_apply continuous_const
  have he (θ : ℝ) : HasDerivAt (mix x y) (y-x) θ := by
    simpa only [mix,one_smul] using! ((hasDerivAt_id' θ).smul_const (y-x)).const_add x
  have h₁ (θ : ℝ) : HasDerivAt (fun s ↦ f (mix x y s)) (H θ) θ :=
    (hd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ (he θ)
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h₁ s)
    (hh.intervalIntegrable (μ := volume) 0 1)
  have hz : mix x y 0 = x := by simp [mix]
  have ho : mix x y 1 = y := by simp [mix]
  rw [hz,ho] at h₂
  rw [← h₂,← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  have hi : Continuous (fun θ ↦ F (mix x y θ)*‖y-x‖) :=
    (hc.comp hu).mul continuous_const
  apply norm_integral_le_of_norm_le (hi.intervalIntegrable 0 1).1
  filter_upwards with θ
  exact ((fderiv ℝ f (mix x y θ)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))

theorem constant_change {m : Fn} {C : ℝ} (hm : Bounds m C)
    (hd : ContDiff ℝ 1 m) (x y : Plane) : |m y-m x| ≤ C*‖y-x‖ := by
  have he := line_change hd continuous_const hm.grad x y
  simpa only [Real.norm_eq_abs,intervalIntegral.integral_const,sub_zero,one_smul] using he

theorem inverse_change {m : Fn} {C : ℝ} (hm : Bounds m C)
    (hd : ContDiff ℝ 1 m) (x y : Plane) :
    |2/m y-2/m x| ≤ 2*C^3*‖y-x‖ := by
  have hx := hm.pos x
  have hy := hm.pos y
  have hC := hm.cp
  have he : 2/m y-2/m x = 2*(1/m x)*(1/m y)*(m x-m y) := by
    field_simp
    <;> ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*(1/m x)*(1/m y)),abs_sub_comm]
  apply (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (hm.inv x) (by norm_num : (0:ℝ) ≤ 2))
      (hm.inv y) (by positivity) (by positivity))
    (constant_change hm hd x y) (abs_nonneg _) (by positivity)).trans_eq
  ring

def speedCost (C : ℝ) := 2*C + 2*C^3*(C+1)

theorem velocity_change {m : Fn} {C : ℝ} (hm : Bounds m C)
    (hd : ContDiff ℝ 1 m) (x y p q : Plane) (hp : ‖p‖ ≤ C+1) :
    ‖Coarse.velocity m y q-Coarse.velocity m x p‖ ≤ speedCost C * (‖y-x‖+‖q-p‖) := by
  have hC := hm.cp
  have hy := hm.pos y
  have he : Coarse.velocity m y q-Coarse.velocity m x p =
      (2/m y) • (q-p) + (2/m y-2/m x) • p := by
    unfold Coarse.velocity
    rw [smul_sub,sub_smul]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2/m y)]
  have hy' : 2/m y ≤ 2*C := by
    rw [show 2/m y = 2*(1/m y) by ring]
    exact mul_le_mul_of_nonneg_left (hm.inv y) (by norm_num)
  apply (add_le_add (mul_le_mul_of_nonneg_right hy' (norm_nonneg _))
    (mul_le_mul (inverse_change hm hd x y) hp (norm_nonneg _) (by positivity))).trans
  unfold speedCost
  nlinarith only [mul_nonneg (by positivity : (0:ℝ) ≤ 2*C^3*(C+1)) (norm_nonneg (q-p)),
    mul_nonneg (by positivity : (0:ℝ) ≤ 2*C) (norm_nonneg (y-x))]

theorem impulse_smooth {f : Fn} (h : test f) : ContDiff ℝ 1 (impulse f) := by
  have hx : ContDiff ℝ 1 (route (basis 0) f) :=
    (test_route h _).1.of_le (by norm_num)
  have hy : ContDiff ℝ 1 (route (basis 1) f) :=
    (test_route h _).1.of_le (by norm_num)
  unfold impulse pair
  exact ((contDiff_const.mul hx).smul_const (basis 0)).add
    ((contDiff_const.mul hy).smul_const (basis 1))

theorem force_change {m f : Fn} {A r : ℝ} (h : Mollified m A r f)
    (X Y : ℝ → Plane) (t : ℝ) :
    ‖force m (Y t)-force m (X t)‖ ≤
      2*cost (size f) X Y t * ‖Y t-X t‖ + 2*(A*rate r) := by
  have he := line_change (impulse_smooth h.regular)
    (continuous_const.mul (size_cont h.regular)) (impulse_bound h.regular) (X t) (Y t)
  simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at he
  have hx := h.derivative (X t)
  have hy := h.derivative (Y t)
  rw [norm_sub_rev] at hy
  have triangle (x y z : Plane) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  apply (triangle (force m (Y t)) (impulse f (Y t)) (force m (X t))).trans
  apply (add_le_add hy
    ((triangle (impulse f (Y t)) (impulse f (X t)) (force m (X t))).trans
      (add_le_add he hx))).trans_eq
  unfold cost segment
  ring

#print axioms line_change
#print axioms constant_change
#print axioms inverse_change
#print axioms velocity_change
#print axioms impulse_smooth
#print axioms force_change

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
