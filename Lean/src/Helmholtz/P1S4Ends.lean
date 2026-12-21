import Helmholtz.P1S4Mask

/-! Lemma 4.7, C. Input-side and output-side momentum cutoffs
give opposite Fourier signs. Both amplitudes are integrable with
explicit bounds polynomial in h⁻¹ for the scaled masks. -/
noncomputable section
open MeasureTheory FourierTransform Helmholtz.Data Helmholtz.P1S4Mode
open scoped SchwartzMap
namespace Helmholtz.P1S4Mask

abbrev Func := Plane → ℂ

def input (a f : Func) (x : Plane) := ∫ u, row a u x * f u
def output (a f : Func) (x : Plane) := ∫ u, row a x u * f u

variable {a f g : Func}

theorem reflected (f : Func) (ξ : Plane) :
    𝓕 (fun x => f (-x)) ξ = 𝓕⁻ f ξ := by
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_eq,Real.fourier_eq,← integral_neg_eq_self]
  simp only [inner_neg_left,inner_neg_right,neg_neg]

theorem input_eq (ha : Integrable a) (hf : Integrable f) :
    input a f = 𝓕 (fun ξ => a ξ * 𝓕⁻ f ξ) := by
  ext x : 1
  have h := (P1S4Mode.identity (-x) ha hf.comp_neg).2
  rw [← integral_neg_eq_self (fun y => row a (-x) y * f (-y))] at h
  have he (y : Plane) : row a (-x) (-y) = row a y x := by
    unfold row
    rw [show -x - -y = y-x by abel]
  simp only [neg_neg,he,reflected] at h
  unfold input
  rw [← h,Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [mode,Circle.smul_def,smul_eq_mul,inner_neg_left,real_inner_comm x,mul_assoc]

theorem output_eq (ha : Integrable a) (hf : Integrable f) :
    output a f = 𝓕⁻ (fun ξ => a ξ * 𝓕 f ξ) := by
  ext x : 1
  rw [output,← (P1S4Mode.identity x ha hf).2,Real.fourierInv_eq_fourier_neg,Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [mode,Circle.smul_def,smul_eq_mul,inner_neg_right,neg_neg,real_inner_comm x,mul_assoc]

theorem fourier_bound (f : Func) (x : Plane) :
    ‖𝓕 f x‖ ≤ ∫ y, ‖f y‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem amplitude (ha : Integrable a) (hf : Integrable f) :
    Integrable (fun ξ => a ξ * 𝓕 f ξ) ∧
      (∫ ξ, ‖a ξ * 𝓕 f ξ‖) ≤ (∫ ξ, ‖a ξ‖) * (∫ u, ‖f u‖) := by
  have hm := ha.norm.mul_const (∫ u, ‖f u‖)
  have hb : ∀ᵐ ξ ∂volume, ‖a ξ * 𝓕 f ξ‖ ≤ ‖a ξ‖ * (∫ u, ‖f u‖) :=
    Filter.Eventually.of_forall fun ξ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (fourier_bound f ξ) (norm_nonneg _)
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous (L:=innerₗ Plane)
    Real.continuous_fourierChar continuous_inner hf
  exact ⟨hm.mono' (ha.aestronglyMeasurable.mul hc.aestronglyMeasurable) hb,
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hm hb).trans_eq (integral_mul_const _ _)⟩

theorem inverse_amplitude (ha : Integrable a) (hf : Integrable f) :
    Integrable (fun ξ => a ξ * 𝓕⁻ f ξ) ∧
      (∫ ξ, ‖a ξ * 𝓕⁻ f ξ‖) ≤ (∫ ξ, ‖a ξ‖) * (∫ u, ‖f u‖) := by
  have h := amplitude ha hf.comp_neg
  simpa only [reflected,integral_neg_eq_self (fun u => ‖f u‖)] using h

#print axioms reflected
#print axioms input_eq
#print axioms output_eq
#print axioms fourier_bound
#print axioms amplitude
#print axioms inverse_amplitude
end Helmholtz.P1S4Mask
end
