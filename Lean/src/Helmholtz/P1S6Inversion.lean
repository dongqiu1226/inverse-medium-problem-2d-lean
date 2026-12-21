import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Helmholtz.P1S6Cone

/-! Section 6. One-dimensional Fourier inversion in the physical normalization. -/
noncomputable section
open scoped ContDiff Real FourierTransform
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def traceX (ψ : ℝ → ℂ) (w : ℝ × ℝ → ℂ) (y x : ℝ) := ψ x * w (x,y)
def band (a b κ : ℝ) := Icc (a*κ/(2*π)) (b*κ/(2*π))
def leakage (a b κ : ℝ) (f : ℝ → ℂ) := ∫ r in (band a b κ)ᶜ, ‖𝓕 f r‖

variable {ψ f : ℝ → ℂ} {w : ℝ × ℝ → ℂ}

theorem Patch.trace_test (hw : Patch w) (hψ : Test ψ) (y : ℝ) :
    Test (traceX ψ w y) :=
  ⟨hψ.smooth.mul (hw.lineX y).smooth,hψ.compact.mul_right⟩

theorem trace_transform (ψ : ℝ → ℂ) (w : ℝ × ℝ → ℂ) (y r : ℝ) :
    𝓕 (traceX ψ w y) r = row (2*π*r) ψ w y := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold traceX row slice kernel wave
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  dsimp only
  rw [smul_eq_mul,← mul_assoc]
  push_cast
  rw [show -2 * (π:ℂ) * x * r * Complex.I = -Complex.I * (2*π*r) * x by ring]

theorem Test.transform_integrable (hf : Test f) : Integrable (𝓕 f) :=
  (𝓕 (hf.compact.toSchwartzMap hf.smooth)).integrable

theorem Test.invert_le (hf : Test f) (x : ℝ) : ‖f x‖ ≤ ∫ r, ‖𝓕 f r‖ := by
  have hi := hf.smooth.continuous.integrable_of_hasCompactSupport (μ:=volume) hf.compact
  have he := hi.fourierInv_fourier_eq hf.transform_integrable (v:=x)
    hf.smooth.continuous.continuousAt
  rw [← he,Real.fourierInv_eq']
  apply norm_integral_le_of_norm_le hf.transform_integrable.norm
  exact Eventually.of_forall (fun r => by simp [smul_eq_mul,Complex.norm_exp])

theorem Test.band_invert {a b κ R : ℝ} (hf : Test f) (x : ℝ) (ha : a ≤ b) (hk : 0 ≤ κ)
    (h : ∀ r ∈ band a b κ, ‖𝓕 f r‖ ≤ R) :
    ‖f x‖ ≤ ((b-a)/(2*π))*κ * R + leakage a b κ f := by
  refine (hf.invert_le x).trans ?_
  rw [← integral_add_compl (show MeasurableSet (band a b κ) from measurableSet_Icc)
    hf.transform_integrable.norm]
  apply add_le_add_left
  refine le_trans (b:=∫ _r in band a b κ, R) ?_ ?_
  · exact integral_mono_ae hf.transform_integrable.norm.integrableOn
      (integrableOn_const measure_Icc_lt_top.ne)
      ((ae_restrict_mem measurableSet_Icc).mono h)
  · rw [setIntegral_const,band,Real.volume_real_Icc_of_le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hk) (by positivity)),
      smul_eq_mul]
    exact le_of_eq (by ring)

#print axioms Patch.trace_test
#print axioms trace_transform
#print axioms Test.transform_integrable
#print axioms Test.invert_le
#print axioms Test.band_invert
end Helmholtz.Instability.P1Strip
