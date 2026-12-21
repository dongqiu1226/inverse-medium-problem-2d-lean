import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Helmholtz.P1S6Pencil

/-! Section 6. Horizontal Fourier moments with an arbitrary smooth compact cutoff. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def wave (ξ x : ℝ) := Complex.exp (-Complex.I * (ξ:ℂ) * (x:ℂ))
def kernel (ξ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) := wave ξ x * ψ x
def slice (ξ : ℝ) (ψ f : ℝ → ℂ) := ∫ x, kernel ξ ψ x * f x

variable {ψ f g : ℝ → ℂ}

theorem wave_norm (ξ x : ℝ) : ‖wave ξ x‖ = 1 := by
  simp [wave,Complex.norm_exp]

theorem wave_deriv (ξ x : ℝ) : HasDerivAt (wave ξ) (-Complex.I * ξ * wave ξ x) x := by
  have hd := (((hasDerivAt_id' x).ofReal_comp.const_mul (-Complex.I * ξ)).cexp)
  simpa only [Complex.ofReal_one,mul_one,mul_comm (-Complex.I * (ξ:ℂ)) (wave ξ x)]
    using! hd

theorem kernel_deriv (ξ : ℝ) (hψ : Test ψ) :
    deriv (kernel ξ ψ) = fun x => -Complex.I * ξ * kernel ξ ψ x + kernel ξ (deriv ψ) x := by
  funext x
  have hd := ((wave_deriv ξ x).mul (hψ.smooth.differentiable (by simp) x).hasDerivAt).deriv
  refine hd.trans ?_
  unfold kernel
  ring

theorem kernel_test (ξ : ℝ) (hψ : Test ψ) : Test (kernel ξ ψ) := by
  have hs : ContDiff ℝ ∞ (wave ξ) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact ⟨hs.mul hψ.smooth,hψ.compact.mul_left⟩

theorem Test.product_integrable (hf : Test f) (hg : Continuous g) :
    Integrable (fun y => f y * g y) :=
  (hf.smooth.continuous.mul hg).integrable_of_hasCompactSupport hf.compact.mul_right

theorem slice_deriv (ξ : ℝ) (hψ : Test ψ) (hf : ContDiff ℝ ∞ f) :
    slice ξ ψ (deriv f) = Complex.I * ξ * slice ξ ψ f - slice ξ (deriv ψ) f := by
  have hk := kernel_test ξ hψ
  have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.iterate_deriv 1 hf
  have h : (∫ x, kernel ξ ψ x * deriv f x) = -∫ x, deriv (kernel ξ ψ) x * f x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hk.smooth.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hf.differentiable (by simp) x).hasDerivAt)
      (hk.product_integrable hd.continuous) (hk.d.product_integrable hf.continuous)
      (hk.product_integrable hf.continuous)
  unfold slice
  rw [h,kernel_deriv ξ hψ]
  simp only [add_mul,mul_assoc (-Complex.I * (ξ:ℂ))]
  rw [integral_add ((hk.product_integrable hf.continuous).const_mul (-Complex.I * ξ))
    ((kernel_test ξ hψ.d).product_integrable hf.continuous),integral_const_mul]
  ring

theorem slice_second (ξ : ℝ) (hψ : Test ψ) (hf : ContDiff ℝ ∞ f) :
    slice ξ ψ (deriv (deriv f)) = -(ξ:ℂ)^2*slice ξ ψ f -
      2*Complex.I*ξ*slice ξ (deriv ψ) f + slice ξ (deriv (deriv ψ)) f := by
  have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.iterate_deriv 1 hf
  rw [slice_deriv ξ hψ hd,slice_deriv ξ hψ hf,slice_deriv ξ hψ.d hf]
  linear_combination (ξ:ℂ)^2 * slice ξ ψ f * Complex.I_sq

#print axioms wave_norm
#print axioms wave_deriv
#print axioms kernel_deriv
#print axioms kernel_test
#print axioms Test.product_integrable
#print axioms slice_deriv
#print axioms slice_second
end Helmholtz.Instability.P1Strip
