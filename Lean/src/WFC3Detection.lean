import WFC0Half
import WFC3Normalize

/-! TeX 2616–2634. The physical medium difference has at least half
its L² norm in the shell, uniformly in the signed parameter. -/
noncomputable section
open Filter MeasureTheory Helmholtz.Data Helmholtz.Critical.WFC0
open scoped FourierTransform Real
namespace Helmholtz.Instability.Strip

def HalfBand (p m : Medium) (N : ℝ) : Prop :=
  energyError p m ^ 2 / 4 ≤
    ∫ ξ in shell N, ‖𝓕 (fun z => ((p.n z - m.n z : ℝ) : ℂ)) ξ‖^2

namespace LensData
variable {R P : ℕ} (h : LensData R P)

theorem detect_onPair :
    ∀ᶠ N : ℝ in atTop, ∀ a : ℝ, ∀ p m : Medium,
      p.n = h.model.sampleCoefficient N a → m.n = h.model.sampleCoefficient N (-a) →
      energyError p m = 2 * a * h.mass N → HalfBand p m N := by
  obtain ⟨c,hc,hm⟩ := h.mass_positive
  have hs := half_mass h.model.cc h.model.sc hc (by
    filter_upwards [hm] with N hN
    rw [← h.norm_sq N]
    exact pow_le_pow_left₀ hc.le hN 2)
  filter_upwards [hs] with N hN
  rw [← h.norm_sq N] at hN
  intro a p m hp hm' hg
  have he : (fun z => ((p.n z - m.n z : ℝ) : ℂ)) = (2*a) • ripple h.model.χ N := by
    funext z
    rw [hp,hm',Pi.smul_apply,Complex.real_smul]
    change ((1+h.model.r z + a * (h.model.χ z * Real.cos (N*z 1)) -
      (1+h.model.r z + -a * (h.model.χ z * Real.cos (N*z 1))) : ℝ):ℂ) =
      ((2*a : ℝ):ℂ) * ((h.model.χ z:ℂ) * (Real.cos (N*z 1):ℂ))
    push_cast
    ring
  have hf : 𝓕 ((2*a) • ripple h.model.χ N) = (2*a) • 𝓕 (ripple h.model.χ N) := by
    funext ξ
    rw [Pi.smul_apply,Real.fourier_eq',Real.fourier_eq',← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [Pi.smul_apply,smul_comm]
  rw [HalfBand,hg,he,hf,mul_pow,mul_div_assoc]
  simp_rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [integral_const_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_left hN (sq_nonneg (2*a))

#print axioms detect_onPair
end LensData
end Helmholtz.Instability.Strip
end
