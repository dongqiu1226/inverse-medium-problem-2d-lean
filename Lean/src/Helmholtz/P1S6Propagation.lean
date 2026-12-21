import Helmholtz.P1S6Duhamel

/-! Section 6. Local one-sided propagation of every guided mode at positive horizontal momentum. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def size (ψ : ℝ → ℂ) := ∫ x, ‖ψ x‖

variable {ψ f : ℝ → ℂ} {ξ l : ℝ}

theorem size_nonneg (ψ : ℝ → ℂ) : 0 ≤ size ψ :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem slice_bound (ξ : ℝ) (hψ : Test ψ) {R : ℝ}
    (hf : ∀ x ∈ tsupport ψ, ‖f x‖ ≤ R) :
    ‖slice ξ ψ f‖ ≤ size ψ * R := by
  have hi : Integrable ψ := hψ.smooth.continuous.integrable_of_hasCompactSupport hψ.compact
  rw [slice,size,← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const R) (Eventually.of_forall (fun x => ?_))
  rw [norm_mul,kernel,norm_mul,wave_norm,one_mul]
  by_cases hx : ψ x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (hf x (subset_tsupport _ hx)) (norm_nonneg _)

theorem slice_add (ξ : ℝ) (hψ : Test ψ) {g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    slice ξ ψ (fun x => f x + g x) = slice ξ ψ f + slice ξ ψ g := by
  unfold slice
  simp_rw [mul_add]
  exact integral_add ((kernel_test ξ hψ).product_integrable hf)
    ((kernel_test ξ hψ).product_integrable hg)

theorem slice_scale (ξ : ℝ) (ψ f : ℝ → ℂ) (c : ℂ) :
    slice ξ ψ (fun x => c*f x) = c * slice ξ ψ f := by
  unfold slice
  simp_rw [mul_left_comm (kernel ξ ψ _) c (f _),integral_const_mul]

theorem slice_forward (l ξ : ℝ) (hψ : Test ψ) (hf : ContDiff ℝ ∞ f) :
    Complex.I * ((ξ+l:ℝ):ℂ) * slice ξ ψ f =
      slice ξ ψ (forward l f) + slice ξ (deriv ψ) f := by
  have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.iterate_deriv 1 hf
  unfold forward
  rw [slice_add ξ hψ (g:=fun x => Complex.I*l*f x) hd.continuous (continuous_const.mul hf.continuous),
    slice_deriv ξ hψ hf,slice_scale]
  push_cast
  ring

theorem slice_propagation (hξ : 0 ≤ ξ) (hl : 0 ≤ l) (hψ : Test ψ)
    (hf : ContDiff ℝ ∞ f) {R : ℝ}
    (hs : ∀ x ∈ tsupport ψ, ∀ t ∈ Icc (0:ℝ) π, ‖forced l f (x+t)‖ ≤ R) :
    ξ * ‖slice ξ ψ (defect l f)‖ ≤
      size ψ * (R*π) + ‖slice ξ (deriv ψ) (defect l f)‖ := by
  have hh := congrArg norm (slice_forward l ξ hψ (defect_smooth l hf))
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg hξ hl)] at hh
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hl) (norm_nonneg _))
    (hh.le.trans ((norm_add_le _ _).trans
      (add_le_add_left (slice_bound ξ hψ (fun x hx => duhamel l hf (hs x hx))) _)))

#print axioms size_nonneg
#print axioms slice_bound
#print axioms slice_add
#print axioms slice_scale
#print axioms slice_forward
#print axioms slice_propagation
end Helmholtz.Instability.P1Strip
