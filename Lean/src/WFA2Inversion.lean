import WFA2Plane

/-!
Lemma 3.1. Almost-everywhere inversion for an L¹ function with integrable
Fourier transform. The input need not be continuous. Test the double
transform on compactly supported smooth functions, use the classical
pointwise inversion already in Mathlib on each test, and then reflect.
-/
noncomputable section
open Set MeasureTheory FourierTransform
open scoped Real ContDiff
open Helmholtz.Concentration (Plane hat)
namespace Helmholtz.WFA2

theorem twice_scale (f : Plane → ℂ) (x : Plane) :
    hat (hat f) x = 𝓕 (𝓕 f) x := by
  let c : ℂ := ((2*π:ℝ):ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let g := fun ξ : Plane ↦ Complex.exp (-Complex.I * (inner ℝ ξ x : ℂ)) * hat f ξ
  have hs : (fun ξ ↦ g ((2*π) • ξ)) =
      fun ξ ↦ c⁻¹ * (Complex.exp (↑(-2*π*inner ℝ ξ x)*Complex.I) • 𝓕 f ξ) := by
    funext ξ
    unfold g c
    rw [angular_scale, real_inner_smul_left, smul_eq_mul]
    have he : -Complex.I * ((2*π*inner ℝ ξ x:ℝ):ℂ) =
        ↑(-2*π*inner ℝ ξ x)*Complex.I := by push_cast; ring
    rw [he]
    ring
  change c⁻¹ * (∫ ξ, g ξ) = _
  rw [angular_jacobian g, hs, integral_const_mul, Real.fourier_eq']
  change c⁻¹ * (c^2 * (c⁻¹ * _)) = _
  field_simp
  simp only [mul_comm Complex.I]

theorem cyclic_integrable {f : Plane → ℂ} (hh : Integrable (hat f)) : Integrable (𝓕 f) := by
  have h := (hh.comp_smul (by positivity : (2*π:ℝ) ≠ 0)).const_mul ((2*π:ℝ):ℂ)
  have hc : ((2*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simpa only [angular_scale, mul_inv_cancel_left₀ hc] using h

theorem double_test {f : Plane → ℂ} (hf : Integrable f) (hh : Integrable (𝓕 f))
    (p : SchwartzMap Plane ℂ) :
    (∫ x, p x • f (-x)) = ∫ x, p x • 𝓕 (𝓕 f) x := by
  have hp : ∀ x : Plane, 𝓕 (𝓕 p) x = p (-x) := by
    intro x
    have he := congrFun (p.continuous.fourierInv_fourier_eq p.integrable
      (𝓕 p).integrable) (-x)
    rw [Real.fourierInv_eq_fourier_neg, neg_neg] at he
    exact he
  calc
    _ = ∫ x, 𝓕 (𝓕 p) x • f x := by
      rw [← integral_neg_eq_self (fun x ↦ p x • f (-x)) volume]
      simp only [neg_neg, hp]
    _ = ∫ ξ, 𝓕 p ξ • 𝓕 f ξ := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ Plane) Real.continuous_fourierChar continuous_inner (𝓕 p).integrable hf
    _ = _ := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ Plane) Real.continuous_fourierChar continuous_inner p.integrable hh

theorem plane_inversion (f : Plane → ℂ) (hf : Integrable f) (hh : Integrable (hat f)) :
    f =ᵐ[volume] (fun x ↦ hat (hat f) (-x)) := by
  have hi := cyclic_integrable hh
  have hc : Continuous (𝓕 (𝓕 f)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ Plane)
      Real.continuous_fourierChar continuous_inner hi
  have he : (fun x ↦ f (-x)) =ᵐ[volume] 𝓕 (𝓕 f) := by
    apply ae_eq_of_integral_contDiff_smul_eq
    · exact ((Measure.measurePreserving_neg volume).integrable_comp_of_integrable hf).locallyIntegrable
    · exact hc.locallyIntegrable
    intro g hg hs
    have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
    have h₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    simpa using double_test hf hi (h₁.toSchwartzMap h₂)
  have hn := (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving.tendsto_ae.eventually he
  filter_upwards [hn] with x hx
  change f (- -x) = 𝓕 (𝓕 f) (-x) at hx
  rw [neg_neg] at hx
  rw [twice_scale, hx]

#print axioms twice_scale
#print axioms cyclic_integrable
#print axioms double_test
#print axioms plane_inversion
end Helmholtz.WFA2
end
