import P1S5RealTrace

/-!
Class C. Lemma 5.9, source/main.tex 3102–3112.
A third intercept derivative gives the integrable Fourier majorant
for the first derivative, independently of the inverse profile.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Helmholtz.Concentration Helmholtz.Concentration.Lines
open MeasureTheory Real Filter Set
open scoped Topology FourierTransform
set_option maxHeartbeats 1400000

variable {G : Plane → ℂ} {c : ℝ} {D : ℕ}

theorem growth (t : ℝ) : t^2 ≤ ‖2*(π:ℂ)*Complex.I*(t:ℂ)‖^2 := by
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pi_pos,mul_pow,sq_abs]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right
    (show 1 ≤ (2*π)^2 by nlinarith [pi_gt_three]) (sq_nonneg t)]

theorem trace_hat_int (hg : ConeDecay G c D) (hd : 4 ≤ D) (v : ℝ) :
    Integrable (𝓕 (realTrace G v 1)) := by
  let A : ℕ → ℝ := fun k => ∫ x, ‖realTrace G v k x‖
  have hb (k : ℕ) (t : ℝ) : ‖𝓕 (realTrace G v k) t‖ ≤ A k :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hc : Continuous (𝓕 (realTrace G v 1)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (realTrace_int hg hd (by omega : 1 < D) v)
  apply (integrable_inv_one_add_sq.const_mul (A 1 + A 3)).mono' hc.aestronglyMeasurable
  filter_upwards with t
  have h₃ := hb 3 t
  rw [trace_fourier hg hd (by omega : 2+1 < D),
    trace_fourier hg hd (by omega : 1+1 < D),← mul_assoc,← pow_two,norm_mul,norm_pow] at h₃
  have h₁ := (mul_le_mul_of_nonneg_right (growth t)
    (norm_nonneg (𝓕 (realTrace G v 1) t))).trans h₃
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [hb 1 t,h₁]

theorem trace_inversion (hg : ConeDecay G c D) (hd : 4 ≤ D) (v : ℝ) :
    𝓕⁻ (𝓕 (realTrace G v 1)) = realTrace G v 1 := by
  have hc : Continuous (realTrace G v 1) := continuous_iff_continuousAt.mpr
    fun y => (realTrace_deriv hg hd (by omega : 1+1 < D) v y).continuousAt
  exact hc.fourierInv_fourier_eq (realTrace_int hg hd (by omega) v) (trace_hat_int hg hd v)

#print axioms growth
#print axioms trace_hat_int
#print axioms trace_inversion
end Helmholtz.P1S5Slice
end
