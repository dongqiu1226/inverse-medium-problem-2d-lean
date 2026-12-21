import Helmholtz.P1S6Compare

/-! Section 6. Pass from uniform off-cone Fourier decay to the actual L¹ tails.
Only four ordinary derivatives enter the auxiliary growth bound. -/
noncomputable section
open scoped ContDiff Real FourierTransform
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {f : ℝ → ℂ}

theorem Test.int (hf : Test f) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact

theorem fourier_size (f : ℝ → ℂ) (r : ℝ) : ‖𝓕 f r‖ ≤ size f := by
  rw [Real.fourier_real_eq_integral_exp_smul,size]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [smul_eq_mul,Complex.norm_exp]

theorem Test.deriv_frequency (hf : Test f) (r : ℝ) :
    |r| * ‖𝓕 f r‖ ≤ ‖𝓕 (deriv f) r‖ := by
  rw [Real.fourier_deriv hf.int (hf.smooth.differentiable (by simp)) hf.d.int]
  simp only [smul_eq_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  norm_num
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _)
    (by linarith [Real.two_le_pi])) (norm_nonneg _)

theorem Test.freq_jet (hf : Test f) (r : ℝ) (n : ℕ) :
    |r|^n * ‖𝓕 f r‖ ≤ ‖𝓕 (jet f n) r‖ := by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (abs_nonneg _)).trans ((hf.jet_test n).deriv_frequency r)

def traceSize (f : ℝ → ℂ) := size f + 2*size (jet f 2) + size (jet f 4)

theorem Test.fourier_weight (hf : Test f) (r : ℝ) :
    (1+r^2)^2 * ‖𝓕 f r‖ ≤ traceSize f := by
  have hh (n) := (hf.freq_jet r n).trans (fourier_size (jet f n) r)
  have ha := hh 2
  have hb := hh 4
  rw [sq_abs] at ha
  rw [show |r|^4 = r^4 by simpa using Even.pow_abs (by decide : Even 4) r] at hb
  unfold traceSize
  linarith [fourier_size f r]

theorem Test.weighted_leak {a b κ H : ℝ} (hf : Test f) (hH : 0 ≤ H)
    (h : ∀ r ∉ band a b κ, (1+r^2) * ‖𝓕 f r‖ ≤ H) :
    leakage a b κ f ≤ H*π := by
  have hi := integrable_inv_one_add_sq.const_mul H
  refine le_trans (b:=∫ r in (band a b κ)ᶜ, H*(1+r^2)⁻¹)
    (integral_mono_ae hf.transform_integrable.norm.integrableOn hi.integrableOn ?_) ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet (band a b κ)ᶜ from
      measurableSet_Icc.compl)] with r hr
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 1+r^2),mul_comm]
    exact h r hr
  · refine (setIntegral_le_integral hi (Eventually.of_forall (fun r =>
      mul_nonneg hH (by positivity)))).trans ?_
    rw [integral_const_mul,integral_univ_inv_one_add_sq]

#print axioms Test.int
#print axioms fourier_size
#print axioms Test.deriv_frequency
#print axioms Test.freq_jet
#print axioms Test.fourier_weight
#print axioms Test.weighted_leak
end Helmholtz.Instability.P1Strip
