import Helmholtz.P1S6Slide

/-! Section 6. The scalar estimate requires only the corresponding localized
Fourier coefficients of the residual throughout the segment. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ f : ℝ → ℂ} {l ξ : ℝ}

theorem Test.transport (hf : Test f) (hψ : Test ψ) (hξ : 0 ≤ ξ) (hl : 0 ≤ l)
    {R : ℝ} (hs : ∀ t ∈ Icc (0:ℝ) π, ‖slide ξ ψ (forced l f) t‖ ≤ R) :
    ξ * ‖defect l (slide ξ ψ f) 0‖ ≤ R * π + ‖defect l (slide ξ (deriv ψ) f) 0‖ := by
  have hd := duhamel l (hf.slide_test ξ hψ).smooth (x:=0) (R:=R)
    (fun t ht => by rw [zero_add,hf.slide_forced l ξ hψ]; exact hs t ht)
  have hi : Complex.I * ((ξ+l:ℝ):ℂ) * defect l (slide ξ ψ f) 0 =
      forward l (defect l (slide ξ ψ f)) 0 + defect l (slide ξ (deriv ψ) f) 0 := by
    rw [forward_defect l (hf.slide_test ξ hψ).smooth,hf.slide_forward l ξ hψ,
      hf.slide_forward l ξ hψ,defect,defect]
    ring
  have hh := congrArg norm hi
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg hξ hl)] at hh
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hl) (norm_nonneg _))
    (hh.le.trans ((norm_add_le _ _).trans (add_le_add_left hd _)))

def phase (q : ℝ) := -Complex.I * Complex.exp (((q+1/2:ℝ):ℂ)*π*Complex.I)

theorem phase_mode (q : ℝ) (m : ℕ) :
    (-1:ℂ)^m * wave (-(q-m)) π = phase q := by
  rw [wave,phase]
  have he : -Complex.I * ((-(q-(m:ℝ)):ℝ):ℂ) * π =
      (((q+1/2:ℝ):ℂ)*π*Complex.I) + (m:ℂ)*(-((π:ℂ)*Complex.I)) +
        -((π:ℂ)/2*Complex.I) := by push_cast; ring
  rw [he,Complex.exp_add,Complex.exp_add,Complex.exp_nat_mul,
    Complex.exp_neg_pi_mul_I,Complex.exp_neg,Complex.exp_pi_div_two_mul_I,Complex.inv_I]
  have hp : (-1:ℂ)^m * (-1:ℂ)^m = 1 := by rw [← mul_pow]; simp
  linear_combination (-Complex.I * Complex.exp (((q+1/2:ℝ):ℂ)*π*Complex.I)) * hp

theorem phase_norm (q : ℝ) : ‖phase q‖ = 1 := by
  rw [← phase_mode q 0,norm_mul,wave_norm,pow_zero,norm_one,mul_one]

#print axioms Test.transport
#print axioms phase_mode
#print axioms phase_norm
end Helmholtz.Instability.P1Strip
