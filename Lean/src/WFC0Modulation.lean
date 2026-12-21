import Helmholtz.Data

/-! TeX 2235–2248. The two sidebands of the real oscillating profile.
The argument of the cosine uses angular frequency N. -/
noncomputable section
open MeasureTheory Helmholtz.Data
open scoped Real FourierTransform
namespace Helmholtz.Critical.WFC0

def center (N : ℝ) : Plane := (N/(2*π)) • EuclideanSpace.single (1 : Fin 2) (1:ℝ)

theorem center_norm {N : ℝ} (h : 0 ≤ N) : ‖center N‖ = N/(2*π) := by
  simp [center,norm_smul,Real.norm_of_nonneg (show 0 ≤ N/(2*π) by positivity)]

theorem modulation (f : Plane → ℂ) (hf : Integrable f) (N : ℝ) (ξ : Plane) :
    𝓕 (fun z : Plane => f z * (Real.cos (N*z 1) : ℂ)) ξ =
      (𝓕 f (ξ-center N) + 𝓕 f (ξ- -center N)) / 2 := by
  have hi (η : Plane) : Integrable (fun z : Plane =>
      Complex.exp ((↑(-2 * π * inner ℝ z η) * Complex.I)) • f z) := by
    refine hf.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    simp [smul_eq_mul, Complex.norm_exp]
  rw [Real.fourier_eq',Real.fourier_eq',Real.fourier_eq',← integral_add (hi _) (hi _),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  have hz : 2*π*inner ℝ z (center N) = N*z 1 := by
    rw [center,real_inner_smul_right,real_inner_comm]
    simp [EuclideanSpace.inner_single_left]
    <;> field_simp [Real.pi_ne_zero]
  rw [inner_sub_right,inner_sub_right,inner_neg_right,
    show -2*π*(inner ℝ z ξ - inner ℝ z (center N)) =
      -2*π*inner ℝ z ξ + N*z 1 by linarith,
    show -2*π*(inner ℝ z ξ - -inner ℝ z (center N)) =
      -2*π*inner ℝ z ξ + -(N*z 1) by linarith,
    Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_neg (N*z 1),
    add_mul,add_mul,Complex.exp_add,Complex.exp_add,Complex.ofReal_cos,Complex.cos]
  simp only [smul_eq_mul]
  ring

#print axioms center_norm
#print axioms modulation
end Helmholtz.Critical.WFC0
end
