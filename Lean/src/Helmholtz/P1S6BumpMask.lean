import Helmholtz.P1S6Small
import Helmholtz.P1S6BumpDensity

/-! Lemma 6.3, lines 2513–2555. Class C. Actual nested smooth masks of arbitrary radius. The identity of convolutions follows from a pointwise identity of spatial profiles in Schwartz space. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Cutoff
open MeasureTheory FourierTransform SchwartzMap Complex
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable [MeasurableSpace E] [BorelSpace E] (χ : ContDiffBump (0:E))

theorem kernel_nested (σ : ContDiffBump (0:E)) (hs : σ.rOut ≤ χ.rIn) :
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (kernel χ) (kernel σ) = kernel σ := by
  have he : 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
      (kernel χ) (kernel σ)) = 𝓕 (kernel σ) := by
    rw [fourier_convolution,kernel,kernel,fourier_fourierInv_eq,fourier_fourierInv_eq]
    ext x : 1
    rw [pairing_apply_apply]
    change (χ x:ℂ) * (σ x:ℂ) = (σ x:ℂ)
    rcases le_total (dist x 0) χ.rIn with h|h
    · rw [χ.one_of_mem_closedBall h,Complex.ofReal_one,one_mul]
    rw [σ.zero_of_le_dist (hs.trans h),Complex.ofReal_zero,mul_zero]
  simpa only [fourierInv_fourier_eq] using congrArg (fun f : 𝓢(E, ℂ) => 𝓕⁻ f) he

theorem density_nested (σ : ContDiffBump (0:E)) (hs : σ.rOut ≤ χ.rIn) :
    Nested volume (density χ) (density σ) := by
  intro z
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul,density_real]
  have he := congrArg (fun f : 𝓢(E, ℂ) => f z) (kernel_nested χ σ hs)
  rw [SchwartzMap.convolution_apply] at he
  exact he

theorem profile_mask :
    ∃ K : Mask E, Realizes volume (density χ) K ∧ Rapid K := by
  let σ : ContDiffBump (0:E) := ⟨χ.rIn/2,χ.rIn,half_pos χ.rIn_pos,half_lt_self χ.rIn_pos⟩
  obtain ⟨K,hK⟩ := exists_mask (density_ok χ)
  exact ⟨K,hK,rapid_of_nested (density_ok χ) (density_ok σ) (density_nested χ σ le_rfl) hK⟩

theorem spatial_profile (x : E) :
    𝓕 (fun y => (density χ y : ℂ)) x = (χ x:ℂ) := by
  simp only [density_real]
  change 𝓕 ((kernel χ) : E → ℂ) x = _
  rw [← fourier_coe,kernel,fourier_fourierInv_eq]
  rfl

#print axioms kernel_nested
#print axioms density_nested
#print axioms profile_mask
#print axioms spatial_profile
end Cutoff
end Helmholtz.Instability.P1Flow

