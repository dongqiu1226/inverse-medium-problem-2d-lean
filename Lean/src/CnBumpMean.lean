import CnLogarithm

/-!
Appendix A, formula before (trace) and line 2680. On the support of the unscaled kernel the displacement is at most ε. The estimates below specialize a power modulus to ε=r^4.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

variable {ρ f : Fn} {r L : ℝ}

theorem Bump.mul_int (h : Bump ρ) (hf : Continuous f) :
    Integrable (fun z : Plane ↦ ρ z * f z) := by
  apply (h.smooth.1.continuous.mul hf).integrable_of_hasCompactSupport
  exact compact_zero (R := 1) (fun z hz ↦ by rw [Pi.mul_apply,h.support z hz,zero_mul])

theorem Bump.mean (h : Bump ρ) (hf : Continuous f) {a b : ℝ}
    (he : ∀ z : Plane, ‖z‖ ≤ 1 → |f z-a| ≤ b) :
    |(∫ z, ρ z*f z)-a| ≤ b := by
  have hi : Integrable ρ := h.smooth.1.continuous.integrable_of_hasCompactSupport h.smooth.2
  have hu (c : ℝ) : c = ∫ z, ρ z*c := by rw [integral_mul_const,h.mass,one_mul]
  calc
    _ = ‖∫ z, (ρ z*f z - ρ z*a)‖ := by
      rw [integral_sub (h.mul_int hf) (hi.mul_const _),Real.norm_eq_abs,← hu]
    _ ≤ ∫ z, ρ z*b := by
      refine norm_integral_le_of_norm_le (hi.mul_const b) ?_
      filter_upwards with z
      rcases le_or_gt ‖z‖ 1 with hz | hz
      · rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.positive z)]
        exact mul_le_mul_of_nonneg_left (he z hz) (h.positive z)
      · rw [h.support z hz,zero_mul,zero_mul,zero_mul,sub_self,norm_zero]
    _ = b := (hu b).symm

theorem displaced {z : Plane} (hz : ‖z‖ ≤ 1) (x : Plane) (r : ℝ) :
    ‖x-r^4 • z - x‖ ≤ r^4 := by
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ r^4)]
  exact mul_le_of_le_one_right (by positivity) hz

theorem approx_value (hρ : Bump ρ) (hf : Continuous f)
    (hq : Quarter f L) (hL : 0 < L) (hr : 0 < r) (x : Plane) :
    |smooth ρ f (r^4) x - f x| ≤ L*r := by
  refine hρ.mean (f := fun z ↦ f (x-r^4 • z)) (hf.comp (show Continuous (fun z : Plane ↦ x-r^4 • z) by fun_prop)) ?_
  exact fun z hz ↦ (hq _ _ _ hr.le (displaced hz x r)).1

theorem approx_axis (hD : SmoothDerivative) (hρ : Bump ρ) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hq : Quarter f L) (hL : 0 < L)
    (hr : 0 < r) (x : Plane) (j : Fin 2) :
    |route (basis j) (smooth ρ f (r^4)) x-route (basis j) f x| ≤ L*r := by
  rw [hD _ _ hf hc hρ.smooth _ (by positivity)]
  have hd : Continuous (route (basis j) f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply hρ.mean (hd.comp (show Continuous (fun z : Plane ↦ x-r^4 • z) by fun_prop))
  intro z hz
  have he := (hq _ _ _ hr.le (displaced hz x r)).2
  have hu := (fderiv ℝ f (x-r^4 • z)-fderiv ℝ f x).le_opNorm (basis j)
  rw [basis_norm,mul_one,ContinuousLinearMap.sub_apply,Real.norm_eq_abs] at hu
  exact hu.trans he

theorem approx_impulse (hD : SmoothDerivative) (hρ : Bump ρ) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hq : Quarter f L) (hL : 0 < L)
    (hr : 0 < r) (x : Plane) :
    ‖impulse (smooth ρ f (r^4)) x - impulse f x‖ ≤ 4*L*r := by
  have he (j : Fin 2) :
      |(impulse (smooth ρ f (r^4)) x - impulse f x) j| ≤ 2*(L*r) := by
    rw [PiLp.sub_apply,impulse_axis,impulse_axis,← mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (approx_axis hD hρ hf hc hq hL hr x j) (by norm_num)
  exact (pair_coarse _).trans ((add_le_add (he 0) (he 1)).trans_eq (by ring))

#print axioms Bump.mul_int
#print axioms Bump.mean
#print axioms displaced
#print axioms approx_value
#print axioms approx_axis
#print axioms approx_impulse

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
