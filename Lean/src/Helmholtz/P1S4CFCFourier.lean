import Helmholtz.P1S4CFCExp

/-! Lemma 4.4, C. Fourier representation of a fixed smooth
function of the resolvent. This integral is in operator norm.
Both signs and the factor 2π follow from Mathlib's inversion. -/
noncomputable section
open NormedSpace ContinuousLinearMap Helmholtz.Data Helmholtz.Interfaces
open MeasureTheory FourierTransform Set Filter
open scoped InnerProduct Real SchwartzMap
namespace Helmholtz.P1S4Evolution

def smooth (A : Op) (g : 𝓢(ℝ,ℂ)) : Op := cfc (fun z : ℂ => g z.re) A

def integrand (g : 𝓢(ℝ,ℂ)) (τ : ℝ) (z : ℂ) :=
  (𝓕 g) τ * character (2*π*τ) z

theorem invert (g : 𝓢(ℝ,ℂ)) (z : ℂ) (hz : z = (z.re:ℂ)) :
    g z.re = ∫ τ, integrand g τ z := by
  have hf : Integrable (𝓕 (⇑g)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 g).integrable
  have he := g.integrable.fourierInv_fourier_eq hf (g.continuous.continuousAt (x:=z.re))
  rw [Real.fourierInv_eq',← SchwartzMap.fourier_coe] at he
  refine he.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with τ
  rw [integrand,character_real _ _ hz,Real.inner_apply,smul_eq_mul,mul_comm]
  rw [show 2*π*(τ*z.re) = 2*π*τ*z.re by ring]

theorem formula {A : Op} (ha : IsSelfAdjoint A) (g : 𝓢(ℝ,ℂ)) :
    smooth A g = ∫ τ : ℝ, (𝓕 g) τ • wave A (2*π*τ) := by
  have hc : Continuous (Function.uncurry (integrand g)) := by
    unfold Function.uncurry integrand character
    fun_prop
  have hb : ∀ᵐ τ : ℝ ∂volume, ∀ z ∈ spectrum ℂ A, ‖integrand g τ z‖ ≤ ‖(𝓕 g) τ‖ := by
    filter_upwards with τ z hz
    rw [integrand,norm_mul,character_real _ _ (ha.mem_spectrum_eq_re hz),
      Complex.norm_exp_ofReal_mul_I,mul_one]
  unfold smooth
  refine (cfc_congr (a:=A) (g:=fun z => ∫ τ, integrand g τ z)
    (fun z hz => invert g z (ha.mem_spectrum_eq_re hz))).trans ?_
  rw [cfc_integral (integrand g) _ A hc.continuousOn hb (𝓕 g).integrable.norm.hasFiniteIntegral
    ha.isStarNormal]
  apply integral_congr_ae
  filter_upwards with τ
  unfold integrand
  rw [cfc_const_mul _ (character (2*π*τ)) A (by unfold character; fun_prop),exponential ha]

theorem integrable_wave {A : Op} (ha : IsSelfAdjoint A) (g : 𝓢(ℝ,ℂ)) :
    Integrable (fun τ : ℝ => (𝓕 g) τ • wave A (2*π*τ)) := by
  refine (𝓕 g).integrable.norm.mono' ?_ ?_
  · exact ((𝓕 g).continuous.smul ((wave_continuous A).comp
      (show Continuous (fun τ : ℝ => 2*π*τ) by fun_prop))).aestronglyMeasurable
  filter_upwards with τ
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (wave_norm ha _)

#print axioms invert
#print axioms formula
#print axioms integrable_wave
end Helmholtz.P1S4Evolution
end
