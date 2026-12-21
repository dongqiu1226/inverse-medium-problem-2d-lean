import Helmholtz.P1S4Wave

/-! Lemma 4.4, C. Exact identification of the time-integrated
frozen product with the kernel of the principal symbol. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.ShortSymbol
open Helmholtz.P1S4Regular Helmholtz.P1S4Circle Helmholtz.P1S4Radial
open scoped Real ContDiff
namespace Helmholtz.P1S4Wave

variable {b d : Symbol} {χ : ℝ → ℝ} {l R c : ℝ} {m n : Plane → ℝ}

theorem lead_integral (h : Cutoffs b d χ l R c) (x z : Plane)
    (hm : 0 < m x) (hn : 0 < n x) :
    (∫ t, lead b χ (m x) x z t * lead d χ (n x) x z (-t)) =
      inverse (principal m n b d χ) x z := by
  by_cases hu : ∃ ξ, b x ξ ≠ 0
  · by_cases hv : ∃ η, d x η ≠ 0
    · obtain ⟨M,hM,hf,hg,hsep⟩ := pair h (m x) (n x) x z hu hv
      obtain ⟨A,w⟩ := h.window
      let f := factor b χ (m x) x z
      let g := factor d χ (n x) x z
      have he (ζ : Plane) :
          osc z ζ * ↑(principal m n b d χ x ζ) =
            scalar * ∫ θ in Ioc (-π) π, (n x:ℂ)/2 *
              after f g (Real.sqrt (n x / m x)) (ζ,θ) := by
        rw [principal_angle w h.radius hm hn]
        simp_rw [show ∀ θ, (n x:ℂ)/2 * after f g (Real.sqrt (n x / m x)) (ζ,θ) =
            osc z ζ * ↑(amplitude b d χ (m x) (n x) x ζ θ) from
              weight_identity b d χ (m x) (n x) x z ζ,
          integral_const_mul,integral_complex_ofReal,Complex.ofReal_mul]
        unfold scalar
        ring
      have hprod (t : ℝ) :
          lead b χ (m x) x z t * lead d χ (n x) x z (-t) =
          scalar * (scalar * (wave (m x) f t * wave (n x) g (-t))) := by
        unfold lead
        change scalar * wave (m x) f t * (scalar * wave (n x) g (-t)) = _
        ring
      simp_rw [hprod,inverse,he,integral_const_mul]
      rw [angular hm hn hf hg hsep (mul_pos h.lower h.angle) hM]
      simp only [integral_const_mul,f,g]
    · push Not at hv
      simp [lead,wave,factor,hv,inverse,principal,density]
  · push Not at hu
    simp [lead,wave,factor,hu,inverse,principal,density]

#print axioms lead_integral
end Helmholtz.P1S4Wave
end
