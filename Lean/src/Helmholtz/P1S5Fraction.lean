import Helmholtz.P1S5Translation

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Integrating the even powers of short differences yields exactly an
odd order of frequency. This permits local testing without differentiating
the kernel in the exterior region.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.P1S5Kernel
open MeasureTheory Filter Real
open scoped Topology
set_option maxHeartbeats 1100000

def wave (x : ℝ) : ℝ := ‖Complex.exp (Complex.I * ((2*π*x : ℝ):ℂ)) - 1‖

def quotient (n : ℕ) (x : ℝ) := (wave x / |x|)^(n+2)

def oscillation (n : ℕ) (t x : ℝ) := wave (t*x)^(n+2) / |t|^(n+2)

theorem wave_continuous : Continuous wave := by
  unfold wave
  fun_prop

theorem wave_phase (t : ℝ) (j : Fin 2) (ξ : Plane) :
    wave (t * ξ j) = ‖phase j ξ t - 1‖ := by
  unfold wave phase factor
  congr 3
  push_cast
  ring

theorem wave_nonneg (x : ℝ) : 0 ≤ wave x := norm_nonneg _

theorem wave_bound (x : ℝ) : wave x ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_I_mul_ofReal,norm_one]
  norm_num

theorem wave_growth (x : ℝ) : wave x ≤ 2*π*|x| := by
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]

theorem wave_zero : wave 0 = 0 := by simp [wave]

theorem quotient_nonneg (n : ℕ) (x : ℝ) : 0 ≤ quotient n x :=
  pow_nonneg (div_nonneg (wave_nonneg x) (abs_nonneg x)) _

theorem quotient_bound (n : ℕ) (x : ℝ) :
    quotient n x ≤ ((2*π)^(n+2) + (2*π)^n * 2^2) * (1+x^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add,mul_one]
  have hx : wave x / |x| ≤ 2*π := by
    by_cases he : x = 0
    · subst x; rw [wave_zero,zero_div]; positivity
    exact (div_le_iff₀ (abs_pos.mpr he)).mpr (wave_growth x)
  have h := div_nonneg (wave_nonneg x) (abs_nonneg x)
  apply add_le_add (pow_le_pow_left₀ h hx _)
  have he : (wave x / |x|) * |x| ≤ 2 := by
    by_cases he : x = 0
    · simp [he]
    rw [div_mul_cancel₀ _ (abs_pos.mpr he).ne']
    exact wave_bound x
  rw [quotient,pow_add,mul_assoc,← sq_abs x,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ h hx _)
    (pow_le_pow_left₀ (mul_nonneg h (abs_nonneg _)) he _) (by positivity) (by positivity)

theorem quotient_int (n : ℕ) : Integrable (quotient n) := by
  have hm : Measurable (quotient n) :=
    (wave_continuous.measurable.div measurable_id.abs).pow_const _
  refine (integrable_inv_one_add_sq.const_mul ((2*π)^(n+2)+(2*π)^n*2^2)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (quotient_nonneg _ _)]
  exact quotient_bound _ _

def κ (n : ℕ) := ∫ t, quotient n t

theorem κ_pos (n : ℕ) : 0 < κ n := by
  apply (integral_pos_iff_support_of_nonneg (quotient_nonneg n) (quotient_int n)).mpr
  have hv : wave (1/2) = 2 := by
    rw [wave,show 2*π*(1/2) = π by ring,Complex.norm_exp_I_mul_ofReal_sub_one,sin_pi_div_two]
    norm_num
  have hc : ContinuousAt (quotient n) (1/2) :=
    (wave_continuous.continuousAt.div continuousAt_id.abs (by norm_num)).pow _
  have hp : 0 < quotient n (1/2) := by rw [quotient,hv]; positivity
  apply Measure.measure_pos_of_mem_nhds volume (x:=(1/2:ℝ))
  filter_upwards [hc.eventually (lt_mem_nhds hp)] with x hx
  exact hx.ne'

theorem oscillation_scale (n : ℕ) (x t : ℝ) :
    oscillation n t x = |x|^(n+2) * quotient n (t*x) := by
  by_cases hx : x = 0
  · simp [oscillation,hx,wave_zero]
  rw [oscillation,quotient,abs_mul,div_pow,mul_pow]
  field_simp

theorem oscillation_int (n : ℕ) (x : ℝ) :
    Integrable (fun t => oscillation n t x) := by
  by_cases hx : x = 0
  · simp [oscillation,hx,wave_zero]
  simp_rw [oscillation_scale]
  exact ((quotient_int n).comp_mul_right' hx).const_mul _

theorem oscillation_integral (n : ℕ) (x : ℝ) :
    (∫ t, oscillation n t x) = |x|^(n+1) * κ n := by
  simp_rw [oscillation_scale]
  rw [integral_const_mul,Measure.integral_comp_mul_right,smul_eq_mul,abs_inv,κ]
  by_cases hx : x = 0
  · simp [hx]
  rw [pow_succ _ (n+1),mul_assoc, mul_inv_cancel_left₀ (abs_pos.mpr hx).ne']

#print axioms wave_continuous
#print axioms wave_phase
#print axioms wave_nonneg
#print axioms wave_bound
#print axioms wave_growth
#print axioms wave_zero
#print axioms quotient_nonneg
#print axioms quotient_bound
#print axioms quotient_int
#print axioms κ_pos
#print axioms oscillation_scale
#print axioms oscillation_int
#print axioms oscillation_integral
end Helmholtz.P1S5Gain
end
