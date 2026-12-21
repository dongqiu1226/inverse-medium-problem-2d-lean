import Helmholtz.P1S5DifferenceMoment

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Recover the full radial moment from two scalar moments and keep
the factor at zero separate from the almost everywhere identities.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data MeasureTheory Filter
set_option maxHeartbeats 1100000

def power (n : ℕ) (U : Plane → ℂ) (ξ : Plane) := ‖ξ‖^n * ‖U ξ‖^2

def Riesz (U : Plane → ℂ) (ξ : Plane) := ‖U ξ‖^2 / ‖ξ‖

variable {U : Plane → ℂ} {W : Plane → ℝ} {n : ℕ}

theorem coordinate (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le ξ j

theorem axis_power (n : ℕ) (ξ : Plane) :
    ‖ξ‖^n ≤ 2^n * (|ξ 0|^n + |ξ 1|^n) := by
  have h : (ξ 0)^2 + (ξ 1)^2 = ‖ξ‖^2 := by
    simpa only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,pow_two] using
      real_inner_self_eq_norm_sq ξ
  have he : ‖ξ‖ ≤ |ξ 0| + |ξ 1| := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [h,sq_abs (ξ 0),sq_abs (ξ 1),mul_nonneg (abs_nonneg (ξ 0)) (abs_nonneg (ξ 1))]
  rcases le_total |ξ 0| |ξ 1| with hx|hx
  · refine (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖ξ‖ ≤ 2 * |ξ 1|) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖ξ‖ ≤ 2 * |ξ 0|) n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem radial_moment (hw : Density W) (hm : ∀ j, Moment n j W) :
    Integrable (fun ξ => ‖ξ‖^(n+1) * W ξ) := by
  have h0 := hm 0
  have h1 := hm 1
  unfold Moment at h0 h1
  refine ((h0.add h1).const_mul ((2:ℝ)^(n+1))).mono'
    (((continuous_norm.pow _).measurable.mul hw.measurable).aestronglyMeasurable) ?_
  filter_upwards with ξ
  change ‖‖ξ‖^(n+1) * W ξ‖ ≤ 2^(n+1) *
    (|ξ 0|^(n+1) * W ξ + |ξ 1|^(n+1) * W ξ)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (hw.nonneg ξ)),
    ← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (axis_power _ _) (hw.nonneg ξ)

theorem riesz_density (hu : Measurable U) (hi : Integrable (Riesz U)) : Density (Riesz U) :=
  ⟨fun ξ => div_nonneg (sq_nonneg _) (norm_nonneg _),by unfold Riesz; fun_prop,hi⟩

theorem riesz_gain (hu : Density (Riesz U)) (hm : ∀ j, Moment n j (Riesz U)) :
    Integrable (power n U) := by
  apply (radial_moment hu hm).congr
  have h : ∀ᵐ ξ ∂(volume : Measure Plane), ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [h] with ξ hξ
  have hh := norm_ne_zero_iff.mpr hξ
  rw [power,Riesz,pow_succ,mul_assoc,mul_div_cancel₀ _ hh]

theorem power_density (hu : Measurable U) (h₀ : Integrable (power 0 U))
    (hn : Integrable (power (n+2) U)) : Density (power 1 U) := by
  have hm : Measurable (power 1 U) := by unfold power; fun_prop
  refine ⟨fun ξ => mul_nonneg (by positivity) (sq_nonneg _),hm,
    (h₀.add hn).mono' hm.aestronglyMeasurable ?_⟩
  filter_upwards with ξ
  simp only [Pi.add_apply,power,pow_zero,pow_one,one_mul,
    Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
  rcases le_total ‖ξ‖ 1 with h|h
  · exact le_add_of_le_of_nonneg (mul_le_of_le_one_left (sq_nonneg _) h) (by positivity)
  exact le_add_of_nonneg_of_le (sq_nonneg _) (mul_le_mul_of_nonneg_right
    ((show ‖ξ‖ ≤ ‖ξ‖^1 by simp).trans (pow_le_pow_right₀ h (by omega))) (sq_nonneg _))

theorem power_moment (hu : Measurable U) (hn : Integrable (power (n+2) U))
    (j : Fin 2) : Moment n j (power 1 U) := by
  refine hn.mono' (by unfold power; fun_prop) ?_
  filter_upwards with ξ
  rw [Real.norm_eq_abs,power,power,pow_one,abs_of_nonneg (by positivity),
    ← mul_assoc,pow_succ _ (n+1)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (coordinate _ _) _) (norm_nonneg _)) (sq_nonneg _)

#print axioms coordinate
#print axioms axis_power
#print axioms radial_moment
#print axioms riesz_density
#print axioms riesz_gain
#print axioms power_density
#print axioms power_moment
end Helmholtz.P1S5Gain
end
