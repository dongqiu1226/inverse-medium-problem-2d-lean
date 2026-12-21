import Mathlib

/-!
Lines 919–963. The common energy integral is bilinear, without conjugation.
The sign is fixed by reflection in Fourier inversion. The result concerns
the main term on the full energy line. Restricting energy and removing the
resolvent errors require the separate microlocal estimates of Lemma 4.3.
-/
noncomputable section
open MeasureTheory FourierTransform

namespace Helmholtz.TwoTimes

/-- Scalar algebra after taking the difference of the two half-line
resolvents in Stone's formula. A and B are the positive/negative time integrals. -/
theorem stone_subtraction {h : ℝ} (hh : 0 < h) (A B rp rm : ℂ) :
    ((Complex.I / h * A + rp) - (-Complex.I / h * B + rm)) /
      (2 * (Real.pi : ℂ) * Complex.I) =
      (A + B) / (2 * (Real.pi : ℂ) * h) +
      (rp - rm) / (2 * (Real.pi : ℂ) * Complex.I) := by
  have hn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := Complex.I_ne_zero
  field_simp
  <;> ring

/-- Fourier duality with no complex conjugation. -/
theorem bilinear_swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ : ℝ, (𝓕 f) ξ * g ξ) = ∫ x : ℝ, f x * (𝓕 g) x := by
  have hc : Continuous (fun p : ℝ × ℝ => innerₗ ℝ p.1 p.2) := by
    change Continuous (fun p : ℝ × ℝ => inner ℝ p.1 p.2)
    exact continuous_fst.inner continuous_snd
  have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar hc hf hg
  rw [hflip] at h
  exact h

theorem reflected_pair {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hgc : Continuous g)
    (hfg : Integrable (𝓕 g)) :
    (∫ ξ : ℝ, (𝓕 f) ξ * (𝓕 g) ξ) = ∫ t : ℝ, f t * g (-t) := by
  rw [bilinear_swap hf hfg]
  apply integral_congr_ae
  filter_upwards with t
  have hx := congrFun (hgc.fourierInv_fourier_eq hg hfg) (-t)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg] at hx
  rw [hx]

/-- Normalised Fourier sample with the sign used in the paper. -/
def sample (r : ℝ) (f : ℝ → ℂ) (E : ℝ) : ℂ :=
  (r : ℂ)⁻¹ * (𝓕 f) (E / -r)

theorem sample_formula {h : ℝ} (hh : 0 < h) (f : ℝ → ℂ) (E : ℝ) :
    sample (2 * Real.pi * h) f E =
      ((2 * Real.pi * h : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, Complex.exp (((t * E / h : ℝ) : ℂ) * Complex.I) * f t := by
  unfold sample
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply congrArg (fun z : ℂ => ((2 * Real.pi * h : ℝ) : ℂ)⁻¹ * z)
  apply integral_congr_ae
  filter_upwards with t
  have e : -2 * Real.pi * t * (E / -(2 * Real.pi * h)) = t * E / h := by
    have hp := Real.pi_ne_zero
    field_simp
    <;> ring
  rw [e, smul_eq_mul]

theorem sample_product {r : ℝ} (hr : 0 < r) (f g : ℝ → ℂ) :
    (∫ E : ℝ, sample r f E * sample r g E) =
      (r : ℂ)⁻¹ * ∫ ξ : ℝ, (𝓕 f) ξ * (𝓕 g) ξ := by
  let G (ξ : ℝ) := (𝓕 f) ξ * (𝓕 g) ξ
  have hchange : (∫ E : ℝ, G (E / -r)) = (r : ℂ) * ∫ ξ : ℝ, G ξ := by
    rw [Measure.integral_comp_div, abs_neg, abs_of_pos hr, Complex.real_smul]
  have hd (E : ℝ) : sample r f E * sample r g E = (r : ℂ)⁻¹ ^ 2 * G (E / -r) := by
    dsimp [sample, G]
    ring
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp_rw [hd]
  rw [integral_const_mul, hchange]
  change _ = (r : ℂ)⁻¹ * ∫ ξ : ℝ, G ξ
  field_simp

/-- Main term in (twotimes). The prefactor h/(2π) and the argument -t
both come out of the computation. -/
theorem common_energy {h : ℝ} (hh : 0 < h) (ω W₁ W₂ : ℝ → ℂ)
    (even : ∀ t, ω (-t) = ω t)
    (h₁ : Integrable (fun t => ω t * W₁ t))
    (h₂ : Integrable (fun t => ω t * W₂ t))
    (hc : Continuous (fun t => ω t * W₂ t))
    (hd : Integrable (𝓕 (fun t => ω t * W₂ t))) :
    (h : ℂ) ^ 2 * (∫ E : ℝ, sample (2 * Real.pi * h) (fun t => ω t * W₁ t) E *
      sample (2 * Real.pi * h) (fun t => ω t * W₂ t) E) =
    (h : ℂ) / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, ω t ^ 2 * W₁ t * W₂ (-t) := by
  rw [sample_product (by positivity : 0 < 2 * Real.pi * h), reflected_pair h₁ h₂ hc hd]
  have coeff : (h : ℂ) ^ 2 * ((2 * Real.pi * h : ℝ) : ℂ)⁻¹ =
      (h : ℂ) / (2 * (Real.pi : ℂ)) := by
    have hn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  rw [← mul_assoc, coeff]
  apply congrArg (fun z : ℂ => (h : ℂ) / (2 * (Real.pi : ℂ)) * z)
  apply integral_congr_ae
  filter_upwards with t
  rw [even]
  ring

#print axioms stone_subtraction
#print axioms bilinear_swap
#print axioms reflected_pair
#print axioms sample_formula
#print axioms sample_product
#print axioms common_energy

end Helmholtz.TwoTimes
end
