import Helmholtz.Concentration
import Helmholtz.SpectralRates

/-!
Lines 615–620 and 666–695. Convert Mathlib's cyclic Fourier convention
to the angular plane convention. The Jacobian in dimension two cancels
the product of the two amplitude factors.
-/
noncomputable section
open MeasureTheory FourierTransform
open scoped Real ComplexConjugate
open Helmholtz.Concentration (Plane hat)
namespace Helmholtz.WFA2

theorem angular_scale (f : Plane → ℂ) (ξ : Plane) :
    hat f ((2*π) • ξ) = ((2*π:ℝ):ℂ)⁻¹ * 𝓕 f ξ := by
  rw [hat, Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem angular_jacobian (g : Plane → ℂ) :
    (∫ ξ, g ξ) = ((2*π:ℝ):ℂ)^2 * ∫ ξ, g ((2*π) • ξ) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane)
    (fun ξ ↦ g ((2*π) • ξ)) (by positivity : 0 ≤ 2*π)
  rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,
    Complex.real_smul, Complex.ofReal_pow] at h
  simpa only [smul_inv_smul₀ (by positivity : 2*π ≠ 0)] using h

variable {f g : Plane → ℂ}

theorem cyclic_rep (hf : Integrable f) (hm : MemLp f 2 volume) :
    (fun ξ ↦ (𝓕 (hm.toLp f)) ξ) =ᵐ[volume] 𝓕 f := by
  have he := hm.coeFn_toLp
  exact (Helmholtz.Nontrapping.fourier_ae _ (hf.congr he.symm)).trans
    (ae_of_all _ fun x ↦ Real.fourier_congr_ae he x)

theorem cyclic_pair (hf : Integrable f) (hm : MemLp f 2 volume)
    (hg : Integrable g) (hn : MemLp g 2 volume) :
    Integrable (fun ξ ↦ 𝓕 f ξ * conj (𝓕 g ξ)) ∧
      (∫ ξ, 𝓕 f ξ * conj (𝓕 g ξ)) = ∫ x, f x * conj (g x) := by
  let u := hm.toLp f
  let v := hn.toLp g
  have he : (fun ξ ↦ inner ℂ ((𝓕 v) ξ) ((𝓕 u) ξ)) =ᵐ[volume]
      (fun ξ ↦ 𝓕 f ξ * conj (𝓕 g ξ)) := by
    filter_upwards [cyclic_rep hf hm, cyclic_rep hg hn] with ξ hx hy
    simp [u, v, hx, hy]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (𝓕 v) (𝓕 u)).congr he, ?_⟩
  rw [← integral_congr_ae he, ← L2.inner_def, Lp.inner_fourier_eq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp, hn.coeFn_toLp] with x hx hy
  simp [u, v, hx, hy]

theorem angular_pair (hf : Integrable f) (hm : MemLp f 2 volume)
    (hg : Integrable g) (hn : MemLp g 2 volume) :
    Integrable (fun ξ ↦ hat f ξ * conj (hat g ξ)) ∧
      (∫ ξ, hat f ξ * conj (hat g ξ)) = ∫ x, f x * conj (g x) := by
  obtain ⟨hi, he⟩ := cyclic_pair hf hm hg hn
  have hscale : (fun ξ ↦ hat f ((2*π) • ξ) * conj (hat g ((2*π) • ξ))) =
      fun ξ ↦ (((2*π:ℝ):ℂ)^2)⁻¹ * (𝓕 f ξ * conj (𝓕 g ξ)) := by
    funext ξ
    rw [angular_scale, angular_scale, map_mul, map_inv₀, Complex.conj_ofReal, ← inv_pow]
    ring
  constructor
  · apply (integrable_comp_smul_iff volume _ (by positivity : 2*π ≠ 0)).mp
    rw [hscale]
    exact hi.const_mul _
  · rw [angular_jacobian (fun ξ ↦ hat f ξ * conj (hat g ξ)), hscale,
      integral_const_mul, mul_inv_cancel_left₀ (pow_ne_zero 2
        (Complex.ofReal_ne_zero.mpr (by positivity : (2*π:ℝ) ≠ 0))), he]

theorem plane_plancherel (f g : Plane → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun ξ ↦ hat f ξ * conj (hat g ξ)) ∧
      (∫ x, f x * conj (g x)) = ∫ ξ, hat f ξ * conj (hat g ξ) := by
  obtain ⟨hi, he⟩ := angular_pair (hf.integrable_of_hasCompactSupport hfc)
    (hf.memLp_of_hasCompactSupport hfc) (hg.integrable_of_hasCompactSupport hgc)
    (hg.memLp_of_hasCompactSupport hgc)
  exact ⟨hi, he.symm⟩

theorem l1_plancherel (f : Plane → ℂ) (hf : Integrable f) (hm : MemLp f 2 volume) :
    Integrable (fun ξ ↦ ‖hat f ξ‖^2) ∧ (∫ ξ, ‖hat f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  obtain ⟨hi, he⟩ := angular_pair hf hm hf hm
  have hs (z : ℂ) : z * conj z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hs] at hi he
  rw [integral_complex_ofReal, integral_complex_ofReal] at he
  refine ⟨hi.re.congr ?_, Complex.ofReal_injective he⟩
  filter_upwards with ξ
  exact Complex.ofReal_re (‖hat f ξ‖^2)

#print axioms angular_scale
#print axioms angular_jacobian
#print axioms cyclic_rep
#print axioms cyclic_pair
#print axioms angular_pair
#print axioms plane_plancherel
#print axioms l1_plancherel
end Helmholtz.WFA2
end
