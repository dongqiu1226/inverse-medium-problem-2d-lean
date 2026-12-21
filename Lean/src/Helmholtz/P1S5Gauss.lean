import Helmholtz.P1RayTests

/-!
Class C, Lemma 5.5, source/main.tex 1659–1663.
Represent the Riesz kernel by a continuum of Gaussian kernels. With
logarithmic scales the Fourier transform interchanges s and -s in
dimension two, and the normalization matches the cycles convention.
-/
noncomputable section
namespace Helmholtz.P1S5Riesz
open Helmholtz.Data MeasureTheory FourierTransform Real Set
set_option maxHeartbeats 1250000

def kernel (s : ℝ) (x : Plane) := 2 * (exp s * exp (-(π * ‖x‖^2) * (exp s)^2))
def gauss (s : ℝ) (x : Plane) : ℂ := (kernel s x : ℂ)

theorem kernel_pos (s : ℝ) (x : Plane) : 0 < kernel s x := by unfold kernel; positivity

theorem kernel_cont : Continuous (fun p : ℝ × Plane => kernel p.1 p.2) := by
  unfold kernel
  fun_prop

theorem scalar_average {b : ℝ} (hb : 0 < b) :
    Integrable (fun s => exp s * exp (-b*(exp s)^2)) ∧
    (∫ s, exp s * exp (-b*(exp s)^2)) = √(π / b) / 2 := by
  let g := fun y : ℝ => exp (-b*y^2)
  have hd (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : HasDerivWithinAt Real.exp (exp x) univ x :=
    (Real.hasDerivAt_exp x).hasDerivWithinAt
  have he : Real.exp '' (univ : Set ℝ) = Ioi 0 := by rw [image_univ,Real.range_exp]
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd
    Real.exp_injective.injOn g
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd
    Real.exp_injective.injOn g
  simp only [he,integrableOn_univ,abs_of_pos (exp_pos _),smul_eq_mul] at hi
  simp only [he,setIntegral_univ,abs_of_pos (exp_pos _),smul_eq_mul] at h
  exact ⟨hi.mp (integrable_exp_neg_mul_sq hb).integrableOn,h.symm.trans (integral_gaussian_Ioi b)⟩

theorem kernel_average {x : Plane} (hx : x ≠ 0) :
    Integrable (fun s => kernel s x) ∧ (∫ s, kernel s x) = ‖x‖⁻¹ := by
  have hp := norm_pos_iff.mpr hx
  obtain ⟨hi,he⟩ := scalar_average (show 0 < π * ‖x‖^2 by positivity)
  refine ⟨hi.const_mul _,?_⟩
  rw [show (fun s => kernel s x) = fun s => 2 * (exp s * exp (-(π * ‖x‖^2) * (exp s)^2))
    by rfl, integral_const_mul,he,show π / (π * ‖x‖^2) = (‖x‖⁻¹)^2 by field_simp,
    Real.sqrt_sq (by positivity)]
  ring

theorem gauss_formula (s : ℝ) :
    gauss s = fun x => ((2*exp s:ℝ):ℂ) * Complex.exp (-((π*(exp s)^2:ℝ):ℂ) * ‖x‖^2) := by
  funext x
  unfold gauss kernel
  rw [← mul_assoc (2:ℝ)]
  rw [Complex.ofReal_mul,Complex.ofReal_exp]
  congr 2
  push_cast
  ring

theorem gauss_integrable (s : ℝ) : Integrable (gauss s) := by
  rw [gauss_formula]
  apply Integrable.const_mul
  have hb : 0 < ((π*(exp s)^2:ℝ):ℂ).re := by rw [Complex.ofReal_re]; positivity
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0:Plane)

theorem gauss_fourier (s : ℝ) : 𝓕 (gauss s) = gauss (-s) := by
  funext w
  rw [gauss_formula,gauss_formula]
  have hb : 0 < ((π*(exp s)^2:ℝ):ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hc (z : ℂ) (f : Plane → ℂ) : 𝓕 (fun x => z * f x) w = z * 𝓕 f w := by
    rw [Real.fourier_eq',Real.fourier_eq',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul]
    ring
  rw [hc,fourier_gaussian_innerProductSpace hb,show (Module.finrank ℝ Plane:ℂ)/2 = 1
    by norm_num [Plane],Complex.cpow_one,← mul_assoc,Real.exp_neg]
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (exp s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos s).ne'
  push_cast
  congr 1
  · field_simp
  congr 1
  field_simp

#print axioms kernel_pos
#print axioms kernel_cont
#print axioms scalar_average
#print axioms kernel_average
#print axioms gauss_formula
#print axioms gauss_integrable
#print axioms gauss_fourier
end Helmholtz.P1S5Riesz
end
