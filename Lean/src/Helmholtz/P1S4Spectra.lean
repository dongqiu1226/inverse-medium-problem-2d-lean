import Helmholtz.P1S4Middle
import Helmholtz.P1S4Triple

/-! Lemma 4.7, C. Assemble the exact spectral data and common
polynomial bounds for the three filtered kernels. -/
noncomputable section
open Set MeasureTheory FourierTransform Helmholtz.Data Helmholtz.P1Path
open Helmholtz.P1S4Triple Helmholtz.P1S4Frequency
namespace Helmholtz.P1S4Mask

variable {Ω : Set Plane} {U h ρ : ℝ} {a b c d f g : Func} {H : Plane → Func}
    {p : Plane} {w : Ends}

theorem preserved (ha : ∀ ξ, a ξ ≠ 0 → box h ρ p ξ) (f : Func) (ξ : Plane)
    (hξ : a ξ * f ξ ≠ 0) : box h ρ p ξ :=
  ha ξ (left_ne_zero_of_mul hξ)

theorem third_power (hu : 1 ≤ U) (ho : volume.real Ω ≤ U) :
    volume.real Ω * (U*U) ≤ U^5 ∧ U*(volume.real Ω * U) ≤ U^5 := by
  have hp := zero_le_one.trans hu
  have h₁ : volume.real Ω * (U*U) ≤ U^5 := by
    refine (mul_le_mul_of_nonneg_right ho (by positivity)).trans ?_
    rw [show U*(U*U) = U^3 by ring]
    exact pow_le_pow_right₀ hu (by decide : 3 ≤ 5)
  exact ⟨h₁,by rwa [mul_left_comm]⟩

theorem fifth_power (hu : 1 ≤ U) (ho : volume.real Ω ≤ U) :
    volume.real Ω * (U * (volume.real Ω * (U * U))) ≤ U^5 ∧
      U * (volume.real Ω * (volume.real Ω * (U * U))) ≤ U^5 := by
  have hp := zero_le_one.trans hu
  have h₁ : volume.real Ω * (U * (volume.real Ω * (U * U))) ≤ U^5 := by
    calc
      _ = (volume.real Ω)^2 * U^3 := by ring
      _ ≤ U^2 * U^3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ho _)
        (by positivity)
      _ = _ := by ring
  exact ⟨h₁,by rwa [mul_left_comm U]⟩

theorem kernel_bounds (hu : 1 ≤ U) (hk : IsCompact Ω) (ho : volume.real Ω ≤ U)
    (ha : Filtered U a) (hb : Filtered U b) (hc : Filtered U c) (hd : Filtered U d)
    (hf : Data Ω U f) (hg : Data Ω U g) (hH : Raw Ω U H) :
    KernelBounds (input a f) (input c g) (middle b d H) (U^5) where
  left x := (ha.test hf hk x).trans (third_power hu ho).1
  middle z y := (hb.send (hH.right_data hk hd y) hk z).trans (fifth_power hu ho).1
  right y := (hc.test hg hk y).trans (third_power hu ho).1
  measL := ha.test_measurable hf.measurable
  measK := hH.middle_measurable hb hd
  measN := hc.test_measurable hg.measurable

def spectra (hu : 1 ≤ U) (hk : IsCompact Ω) (ho : volume.real Ω ≤ U)
    (ha : Filtered U a) (hb : Filtered U b) (hc : Filtered U c) (hd : Filtered U d)
    (hf : Data Ω U f) (hg : Data Ω U g) (hH : Raw Ω U H)
    (h₁ : ∀ ξ, a ξ ≠ 0 → box h ρ (w 1).2 ξ)
    (h₂ : ∀ ξ, b ξ ≠ 0 → box h ρ (w 2).2 ξ)
    (h₃ : ∀ ξ, d ξ ≠ 0 → box h ρ (w 3).2 ξ)
    (h₄ : ∀ ξ, c ξ ≠ 0 → box h ρ (w 5).2 ξ) :
    Spectra (input a f) (input c g) (middle b d H) (U^5) h ρ w where
  a ξ := a ξ * 𝓕⁻ f ξ
  b y η := b η * 𝓕 (right d H y) η
  c ξ := c ξ * 𝓕⁻ g ξ
  d z η := d η * 𝓕⁻ (left b H z) η
  ia := (inverse_amplitude ha.integrable (hf.integrable hk)).1
  ic := (inverse_amplitude hc.integrable (hg.integrable hk)).1
  ib y := (amplitude hb.integrable ((hH.right_data hk hd y).integrable hk)).1
  id z := (inverse_amplitude hd.integrable ((hH.left_data hk hb z).integrable hk)).1
  ampA ξ := (ha.amplitude hf hk ξ).trans (third_power hu ho).2
  ampC ξ := (hc.amplitude hg hk ξ).trans (third_power hu ho).2
  ampB y := by
    have hv := hH.right_data hk hd y
    exact (amplitude hb.integrable (hv.integrable hk)).2.trans
      ((mul_le_mul hb.mass (hv.mass hk) (integral_nonneg fun _ => norm_nonneg _)
        (zero_le_one.trans hu)).trans (fifth_power hu ho).2)
  ampD z := by
    have hv := hH.left_data hk hb z
    exact (inverse_amplitude hd.integrable (hv.integrable hk)).2.trans
      ((mul_le_mul hd.mass (hv.mass hk) (integral_nonneg fun _ => norm_nonneg _)
        (zero_le_one.trans hu)).trans (fifth_power hu ho).2)
  left := input_eq ha.integrable (hf.integrable hk)
  right := input_eq hc.integrable (hg.integrable hk)
  middleZ y z := congrFun (output_eq hb.integrable ((hH.right_data hk hd y).integrable hk)) z
  middleY z y := (hH.swap hk hb hd z y).trans
    (congrFun (input_eq hd.integrable ((hH.left_data hk hb z).integrable hk)) y)
  first := preserved h₁ _
  second y := preserved h₂ _
  third z := preserved h₃ _
  fourth := preserved h₄ _

#print axioms preserved
#print axioms third_power
#print axioms fifth_power
#print axioms kernel_bounds
#print axioms spectra
end Helmholtz.P1S4Mask
end
