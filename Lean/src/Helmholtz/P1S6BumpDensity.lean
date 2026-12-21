import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Convolution
import Helmholtz.P1S6AvgWeight

/-! Lemma 6.3, lines 2513–2555. Class C. A genuine real momentum density from the inverse transform of a smooth radial cutoff. The inverse transform uses the mathlib normalization with 2π in the phase. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Cutoff
open MeasureTheory FourierTransform SchwartzMap Complex
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable [MeasurableSpace E] [BorelSpace E] (χ : ContDiffBump (0:E))

omit [MeasurableSpace E] [BorelSpace E] in
def profile : 𝓢(E, ℂ) :=
  (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)

def kernel : 𝓢(E, ℂ) := 𝓕⁻ (profile χ)

def density (y : E) := (kernel χ y).re

theorem density_real (y : E) : (density χ y : ℂ) = kernel χ y := by
  apply Complex.conj_eq_iff_re.mp
  change conj (𝓕⁻ (profile χ) y) = 𝓕⁻ (profile χ) y
  rw [fourierInv_coe,Real.fourierInv_eq',← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  filter_upwards with z
  change conj (cexp _ * (χ z:ℂ)) = cexp _ * (χ (-z):ℂ)
  rw [χ.neg,inner_neg_left,map_mul,← Complex.exp_conj,Complex.conj_ofReal,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  simp

theorem density_zero : (∫ y, density χ y) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_one]
  simp_rw [density_real]
  have h : 𝓕 (kernel χ) (0:E) = 1 := by
    rw [kernel,fourier_fourierInv_eq]
    change (χ (0:E):ℂ) = 1
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le),Complex.ofReal_one]
  rw [fourier_coe,Real.fourier_eq'] at h
  simpa using h

theorem density_ok : Density volume (density χ) where
  integrable := (kernel χ).integrable.re
  unit := density_zero χ
  moment T := by
    have h := (((kernel χ).integrable_pow_mul volume 1).const_mul 2).add
      (((kernel χ).integrable_pow_mul volume 3).const_mul (2*T^2))
    refine h.congr ?_
    filter_upwards with y
    rw [Pi.add_apply,mass,← Complex.norm_real,density_real]
    ring

#print axioms density_real
#print axioms density_zero
#print axioms density_ok
end Cutoff
end Helmholtz.Instability.P1Flow

