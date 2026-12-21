import NextB2Dense
import Helmholtz.P1Quarter

/-! Spectral test functions for the adjoint estimate. A real test
suffices since the bounded frequency multiplier is real and even.
Its inverse transform is an actual real L² function. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel (liftR lift_integrable lift_fourier)
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real ComplexConjugate
set_option maxHeartbeats 2000000

def Hermitian (F : SpectrumE) := ∀ ξ, conj (F ξ) = F (-ξ)

theorem hermitian_real (v : Contrast) : Hermitian (𝓕 (liftR v)) := by
  intro ξ
  rw [Real.fourier_eq',Real.fourier_eq',← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  change conj (Complex.exp _ * (v x:ℂ)) = Complex.exp _ * (v x:ℂ)
  rw [inner_neg_right,map_mul,← Complex.exp_conj,Complex.conj_ofReal,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  simp

theorem inverse_real {F : SpectrumE} (h : Hermitian F) (x : Plane) :
    ((𝓕⁻ F x).re:ℂ) = 𝓕⁻ F x := by
  apply Complex.conj_eq_iff_re.mp
  rw [Real.fourierInv_eq',← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  filter_upwards with z
  change conj (Complex.exp _ * F z) = Complex.exp _ * F (-z)
  rw [inner_neg_left,map_mul,h,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  simp

theorem real_recover {F : SpectrumE} (h : Hermitian F)
    (hi : Integrable F) (hm : MemLp F 2 volume) :
    ∃ v : Contrast, ⇑(freq v) =ᵐ[volume] F := by
  let u : State := hm.toLp F
  have hu : (u : Plane → ℂ) =ᵐ[volume] F := hm.coeFn_toLp
  let g : State := 𝓕⁻ u
  have hg : (g : Plane → ℂ) =ᵐ[volume] 𝓕⁻ F := by
    filter_upwards [P1Quarter.inverse_rep u (hi.congr hu.symm)] with x hx
    rw [show g x = _ from hx,Real.fourierInv_eq_fourier_neg,
      Real.fourierInv_eq_fourier_neg,Real.fourier_congr_ae hu]
  let v := Complex.reCLM.compLp g
  have hv : (v : Plane → ℝ) =ᵐ[volume] fun x => (g x).re := Complex.reCLM.coeFn_compLp g
  have he : (Complex.ofRealCLM.compLp v : State) = g := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp v,hv,hg] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    exact inverse_real h _
  refine ⟨v,?_⟩
  rw [freq,he,show 𝓕 g = u from fourier_fourierInv_eq _]
  exact hu

def probe (v : Contrast) (n : ℕ) : SpectrumE :=
  (closedBall (0:Plane) (n:ℝ)).indicator (fun ξ => weight ξ • 𝓕 (liftR v) ξ)

theorem probe_hermitian (v : Contrast) (n : ℕ) : Hermitian (probe v n) := by
  intro ξ
  have he : -ξ ∈ closedBall (0:Plane) (n:ℝ) ↔ ξ ∈ closedBall (0:Plane) (n:ℝ) := by simp
  by_cases hx : ξ ∈ closedBall (0:Plane) (n:ℝ)
  · rw [probe,indicator_of_mem hx,indicator_of_mem (he.mpr hx),Complex.real_smul,
      Complex.real_smul,map_mul,Complex.conj_ofReal,hermitian_real v ξ]
    simp [weight]
  rw [probe,indicator_of_notMem hx,indicator_of_notMem (mt he.mp hx),map_zero]

theorem probe_real {v : Contrast} (hv : Integrable (⇑v) volume) (n : ℕ) :
    ∃ u : Contrast, ⇑(freq u) =ᵐ[volume] probe v n := by
  have hc := weight_continuous.smul (hat_cont (lift_integrable hv))
  have hk := isCompact_closedBall (0:Plane) (n:ℝ)
  have hm : Measurable (probe v n) := hc.measurable.indicator measurableSet_closedBall
  apply real_recover (probe_hermitian v n)
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (hc.locallyIntegrable.integrableOn_isCompact hk)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have he : (fun ξ => ‖probe v n ξ‖^2) = (closedBall (0:Plane) (n:ℝ)).indicator
      (fun ξ => ‖weight ξ • 𝓕 (liftR v) ξ‖^2) := by
    funext ξ
    by_cases h : ξ ∈ closedBall (0:Plane) (n:ℝ) <;> simp [probe,h]
  rw [he]
  exact (integrable_indicator_iff measurableSet_closedBall).mpr
    ((hc.norm.pow 2).locallyIntegrable.integrableOn_isCompact hk)

end Helmholtz.Simple.Upper.HalfOrder
end
