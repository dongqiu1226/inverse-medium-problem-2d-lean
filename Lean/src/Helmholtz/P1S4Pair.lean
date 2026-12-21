import Helmholtz.P1Low

/-! Lemma 4.7, lines 1162–1188, C. The two spatial pairings select
a momentum difference and a momentum sum. The estimates only require
an L¹ Fourier tail of the physical multiplier, even if one of the two
spectral amplitudes has a large L∞ norm. -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Tail Helmholtz.P1Fourier
open FourierTransform
open scoped SchwartzMap
namespace Helmholtz.P1Pair

theorem product_integrable {f b : Plane → ℂ} (hf : Integrable f) (hb : Integrable b) :
    Integrable (fun x => f x * 𝓕⁻ b x) := by
  have hc : Continuous (𝓕⁻ b) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ Plane)
      Real.continuous_fourierChar continuous_inner.neg hb
  refine (hf.norm.mul_const (∫ ξ, ‖b ξ‖)).mono'
    (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.fourierInv_eq_fourier_neg]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem physical {f a b : Plane → ℂ} (hf : Integrable f) (ha : Integrable a)
    (hb : Integrable b) :
    (∫ x, 𝓕 a x * (f x * 𝓕⁻ b x)) = ∫ ξ, a ξ * conv b (𝓕 f) ξ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ Plane) Real.continuous_fourierChar continuous_inner ha
    (product_integrable hf hb)
  rw [show (innerₗ Plane).flip = innerₗ Plane by
    ext x y; exact real_inner_comm x y] at h
  rw [← physical_product hf hb]
  exact h

theorem difference {f a b : Plane → ℂ} (hf : Integrable f) (hF : Integrable (𝓕 f))
    (ha : Integrable a) (hb : Integrable b)
    {A S : ℝ} (hA : 0 ≤ A) (hbound : ∀ ξ, ‖a ξ‖ ≤ A)
    (hsep : ∀ ξ η, a ξ ≠ 0 → b η ≠ 0 → S ≤ ‖ξ-η‖) :
    ‖∫ x, 𝓕 a x * (f x * 𝓕⁻ b x)‖ ≤
      A * ((∫ η, ‖b η‖) * ∫ ζ in exterior S, ‖𝓕 f ζ‖) := by
  let F := (exterior S).indicator (𝓕 f)
  have hI : Integrable F := hF.indicator (exterior_meas S)
  have hp (ξ : Plane) : a ξ * conv b (𝓕 f) ξ = a ξ * conv b F ξ := by
    by_cases hξ : a ξ = 0
    · simp [hξ]
    congr 1
    unfold conv
    apply integral_congr_ae
    filter_upwards with η
    by_cases hη : b η = 0
    · simp [hη]
    rw [show F (ξ-η) = 𝓕 f (ξ-η) from Set.indicator_of_mem
      (show ξ-η ∈ exterior S from hsep ξ η hξ hη) _]
  have he : (∫ ζ, ‖F ζ‖) = ∫ ζ in exterior S, ‖𝓕 f ζ‖ := by
    unfold F
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator (exterior_meas S)]
  rw [physical hf ha hb]
  simp_rw [hp]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ ξ, A * ‖conv b F ξ‖ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ((conv_integrable hb hI).norm.const_mul A) ?_
      filter_upwards with ξ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul,← he]
      exact mul_le_mul_of_nonneg_left (norm_conv hb hI) hA

theorem sum {f a b : Plane → ℂ} (hf : Integrable f) (hF : Integrable (𝓕 f))
    (ha : Integrable a) (hb : Integrable b)
    {A S : ℝ} (hA : 0 ≤ A) (hbound : ∀ ξ, ‖a ξ‖ ≤ A)
    (hsep : ∀ ξ η, a ξ ≠ 0 → b η ≠ 0 → S ≤ ‖ξ+η‖) :
    ‖∫ x, 𝓕 a x * (f x * 𝓕 b x)‖ ≤
      A * ((∫ η, ‖b η‖) * ∫ ζ in exterior S, ‖𝓕 f ζ‖) := by
  have hi : Integrable (fun ξ => b (-ξ)) := hb.comp_neg
  have h := difference hf hF ha hi hA hbound
    (fun ξ η hξ hη => by simpa [sub_eq_add_neg] using hsep ξ (-η) hξ hη)
  rw [Real.fourierInv_eq_fourier_comp_neg] at h
  simp only [neg_neg] at h
  rwa [integral_neg_eq_self (fun y => ‖b y‖)] at h

#print axioms product_integrable
#print axioms physical
#print axioms difference
#print axioms sum
end Helmholtz.P1Pair
end
