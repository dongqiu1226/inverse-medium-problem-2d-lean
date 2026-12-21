import CubicJets

/-!
Appendix B.1. Differentiation in the real frequency variable on the
Euclidean plane, with the paper's angular-frequency convention.
The single derivative consumes one of the five powers of decay.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Helmholtz.Concentration.Lines

def gen (v z : Plane) : ℂ := -Complex.I * (inner ℝ z v : ℂ)

namespace AngularDerivative

theorem size_pos (z : Plane) : 0 < sizeAt z := by
  unfold sizeAt
  positivity

theorem norm_le_sizeAt (z : Plane) : ‖z‖ ≤ sizeAt z := by
  have h : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Real.inner_apply, sq]
  apply (sq_le_sq₀ (norm_nonneg z) (size_pos z).le).mp
  rw [h]
  unfold sizeAt
  nlinarith only [abs_nonneg (z 0), abs_nonneg (z 1),
    sq_abs (z 0), sq_abs (z 1), mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1))]

/-- The scalar generator is real linear in the direction. -/
def generator (z : Plane) : Plane →L[ℝ] ℂ :=
  (-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ z))

theorem generator_apply (z v : Plane) : generator z v = gen v z := rfl

theorem generator_continuous : Continuous generator := by
  have hi : Continuous (fun z : Plane => innerSL ℝ z) := (innerSL ℝ).continuous
  unfold generator
  exact (continuous_const (y := -Complex.I)).smul ((continuous_const (y := Complex.ofRealCLM)).clm_comp hi)

theorem generator_norm (z : Plane) : ‖generator z‖ ≤ sizeAt z := by
  refine ContinuousLinearMap.opNorm_le_bound _ (size_pos z).le ?_
  intro v
  rw [generator_apply, gen, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
  exact (norm_inner_le_norm (𝕜 := ℝ) z v).trans
    (mul_le_mul_of_nonneg_right (norm_le_sizeAt z) (norm_nonneg _))

theorem exp_norm (ξ z : Plane) : ‖Complex.exp (gen ξ z)‖ = 1 := by
  simp [gen, Complex.norm_exp, Complex.mul_re]

def weighted (f : Plane → ℂ) (z : Plane) := (sizeAt z : ℂ) * f z

theorem weighted_norm (f : Plane → ℂ) (z : Plane) :
    ‖weighted f z‖ = sizeAt z * ‖f z‖ := by
  rw [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (size_pos z)]

/-- B.1. The same majorant works for all frequencies and all unit vectors. -/
theorem weighted_integrable {f : Plane → ℂ} (hf : Continuous f)
    {A : ℝ} (hA : 0 ≤ A)
    (h₀ : ∀ z, ‖f z‖ ≤ A * (sizeAt z ^ 5)⁻¹) :
    Integrable (weighted f) volume := by
  have hs : Continuous sizeAt := by unfold sizeAt; fun_prop
  have hc : Continuous (weighted f) := (Complex.continuous_ofReal.comp hs).mul hf
  refine integrable_of_decay (D := 4) (by norm_num) hc hA ?_
  intro z
  change ‖weighted f z‖ ≤ A * (sizeAt z ^ 4)⁻¹
  rw [weighted_norm]
  have hp := size_pos z
  calc
    _ ≤ sizeAt z * (A * (sizeAt z ^ 5)⁻¹) :=
      mul_le_mul_of_nonneg_left (h₀ z) hp.le
    _ = _ := by field_simp <;> ring

def kernel (f : Plane → ℂ) (ξ z : Plane) := Complex.exp (gen ξ z) * f z

def differential (f : Plane → ℂ) (ξ z : Plane) : Plane →L[ℝ] ℂ :=
  f z • (Complex.exp (gen ξ z) • generator z)

theorem kernel_continuous {f : Plane → ℂ} (hf : Continuous f) (ξ : Plane) :
    Continuous (kernel f ξ) := by
  unfold kernel gen
  fun_prop

theorem differential_continuous {f : Plane → ℂ} (hf : Continuous f) (ξ : Plane) :
    Continuous (differential f ξ) := by
  have hc : Continuous (fun z => Complex.exp (gen ξ z)) := by unfold gen; fun_prop
  exact hf.smul (hc.smul generator_continuous)

theorem kernel_deriv (f : Plane → ℂ) (ξ z : Plane) :
    HasFDerivAt (fun y => kernel f y z) (differential f ξ z) ξ := by
  have hA : HasFDerivAt (generator z) (generator z) ξ := (generator z).hasFDerivAt
  have h := hA.cexp.const_smul (f z)
  simpa only [kernel, differential, generator_apply, Pi.smul_def, smul_eq_mul, mul_comm] using h

theorem differential_bound (f : Plane → ℂ) (ξ z : Plane) :
    ‖differential f ξ z‖ ≤ ‖weighted f z‖ := by
  rw [differential, norm_smul, norm_smul, exp_norm, one_mul, weighted_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right (generator_norm z) (norm_nonneg _)

/-- B.1. The integral is differentiable as a function on the whole
plane. This theorem also supplies integrability of the operator field. -/
theorem under_integral {f : Plane → ℂ} (hf : Continuous f)
    {A : ℝ} (hA : 0 ≤ A)
    (h₀ : ∀ z, ‖f z‖ ≤ A * (sizeAt z ^ 5)⁻¹) (ξ : Plane) :
    Integrable (differential f ξ) volume ∧
    HasFDerivAt (fun y => ∫ z : Plane, kernel f y z)
      (∫ z : Plane, differential f ξ z) ξ := by
  have hi : Integrable f volume :=
    integrable_of_decay (D := 5) (by norm_num) hf hA h₀
  have hk : Integrable (kernel f ξ) volume := by
    refine hi.norm.mono' (kernel_continuous hf ξ).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [kernel, norm_mul, exp_norm, one_mul, le_refl]
  have hb := (weighted_integrable hf hA h₀).norm
  refine ⟨hb.mono' (differential_continuous hf ξ).aestronglyMeasurable (Eventually.of_forall (differential_bound f ξ)), ?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := kernel f) (F' := differential f) (x₀ := ξ) (μ := volume)
    (s := Set.univ) (bound := fun z => ‖weighted f z‖)
    Filter.univ_mem (Eventually.of_forall fun y =>
      (kernel_continuous hf y).aestronglyMeasurable) hk
    (differential_continuous hf ξ).aestronglyMeasurable ?_ hb ?_
  · exact Eventually.of_forall fun z y _ => differential_bound f y z
  · exact Eventually.of_forall fun z y _ => kernel_deriv f y z

theorem differential_apply (f : Plane → ℂ) (ξ z v : Plane) :
    differential f ξ z v = kernel (fun y => gen v y * f y) ξ z := by
  simp only [differential, ContinuousLinearMap.smul_apply, generator_apply, smul_eq_mul,
    kernel]
  ring

end AngularDerivative

open AngularDerivative in
/-- C. Appendix B.1. Differentiation produces precisely the multiplier
-i ⟨z,v⟩. The prefactor occurs once, and the derivative is real Fréchet. -/
theorem hat_derivative {f : Plane → ℂ} (hf : Continuous f)
    {A : ℝ} (hA : 0 ≤ A) (h₀ : ∀ z, ‖f z‖ ≤ A * (sizeAt z ^ 5)⁻¹) :
    Differentiable ℝ (hat f) ∧
      ∀ v, along (hat f) v = hat (fun z => gen v z * f z) := by
  let c := ((2 * Real.pi : ℝ) : ℂ)⁻¹
  have hd (ξ : Plane) : HasFDerivAt (hat f)
      (c • (∫ z : Plane, differential f ξ z)) ξ := by
    exact (under_integral hf hA h₀ ξ).2.const_smul c
  refine ⟨fun ξ => (hd ξ).differentiableAt, ?_⟩
  intro v
  funext ξ
  have hi := (under_integral hf hA h₀ ξ).1
  rw [along, (hd ξ).fderiv, ContinuousLinearMap.smul_apply]
  have he : (∫ z : Plane, differential f ξ z) v =
      ∫ z : Plane, differential f ξ z v := by
    exact ((ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm hi).symm
  rw [he]
  change c * (∫ z : Plane, differential f ξ z v) =
    c * (∫ z : Plane, AngularDerivative.kernel (fun y => gen v y * f y) ξ z)
  apply congrArg (c * ·)
  apply integral_congr_ae
  filter_upwards with z
  exact differential_apply f ξ z v

#print axioms AngularDerivative.size_pos
#print axioms AngularDerivative.norm_le_sizeAt
#print axioms AngularDerivative.generator_apply
#print axioms AngularDerivative.generator_continuous
#print axioms AngularDerivative.generator_norm
#print axioms AngularDerivative.exp_norm
#print axioms AngularDerivative.weighted_norm
#print axioms AngularDerivative.weighted_integrable
#print axioms AngularDerivative.kernel_continuous
#print axioms AngularDerivative.differential_continuous
#print axioms AngularDerivative.kernel_deriv
#print axioms AngularDerivative.differential_bound
#print axioms AngularDerivative.under_integral
#print axioms AngularDerivative.differential_apply
#print axioms hat_derivative

end Helmholtz.Concentration.Lines
end
