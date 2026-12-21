import Helmholtz.P1S4LegMask
import Helmholtz.P1S4MaskLip

/-! Lemma 4.7, C. The hub admits simultaneous masks at both
endpoints. The two one-sided errors add, and the mask applied
to the first error has uniformly bounded spatial L¹ norm. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Mask Helmholtz.P1S4RawProp
open Helmholtz.P1S4Profile Helmholtz.P1S4Resolvent Helmholtz.P1S4Calculus
open scoped Real SchwartzMap ComplexConjugate InnerProduct
namespace Helmholtz.P1S4Actual

variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b c : Symbol}
variable {β γ : 𝓢(Plane,ℂ)} {δ ε h : ℝ}

theorem physical_cont (hb : Pure b) (hc : Pure c) (hh : 0 < h)
    (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (t : ℝ) :
    Continuous (physical m b c χ h t) :=
  (P1S4Embed.smooth_kernel (hb.realizes hh) (hc.realizes hh) _).continuous

theorem physical_bound (hb : Pure b) (hc : Pure c) (H : Profile χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ h > 0, ∀ t p, ‖physical m b c χ h t p‖ ≤ B*(h^2)⁻¹ := by
  obtain ⟨B,hB,h₁⟩ := norm_bound H.smooth.continuous H.compact
  obtain ⟨A,hA,h₂⟩ := hb.row_norm
  obtain ⟨D,hD,h₃⟩ := hc.row_norm
  refine ⟨A*B*D,by positivity,?_⟩
  intro h hh t p
  have ha : ‖operator m χ h t‖ ≤ B := h₁ _ h t
  unfold physical P1S4Embed.kernel
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (h₂ h hh _)
    ((le_opNorm _ _).trans (mul_le_mul ha (h₃ h hh _) (norm_nonneg _) hB.le))
    (norm_nonneg _) (by positivity)).trans_eq (by field_simp))

theorem middle_error (hb : Pure b) (hc : Pure c) (H : Profile χ)
    (hg : Plateau b β δ) (hd : 0 < δ) (hr : ∀ ξ, conj (β ξ) = β ξ)
    (hk : Plateau c γ ε) (he : 0 < ε) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ h > 0, ∀ t x y,
      ‖middle (mask γ h) (mask β h) (hub (physical m b c χ) h t) x y -
        hub (physical m b c χ) h t x y‖ ≤ D*h^N := by
  obtain ⟨B,hB,h₁⟩ := physical_bound (m:=m) hb hc H
  obtain ⟨D,hD,h₂⟩ := side_error (m:=m) hb hc H hg hd hr N
  obtain ⟨E,hE,h₃⟩ := hub_error (m:=m) hb hc H hk he N
  have hn : 0 ≤ maskCost γ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨maskCost γ * D + E,by positivity,?_⟩
  intro h hh t x y
  let W := physical m b c χ
  have hW : Continuous (Function.uncurry (hub W h t)) := by
    have hu := physical_cont hb hc hh m χ t
    exact continuous_star.comp (hu.comp continuous_swap)
  have hv : Measurable (fun u => hub W h t u y) :=
    (hW.comp (continuous_id.prodMk continuous_const)).measurable
  have h₄ (u) : ‖hub W h t u y‖ ≤ B*(h^2)⁻¹ := by
    rw [hub,RCLike.norm_conj]
    exact h₁ h hh t _
  have h₅ (u) : ‖right (mask β h) (hub W h t) y u - hub W h t u y‖ ≤ D*h^N :=
    h₂ h hh t u y
  have hl := row_lip hh γ x (right_measurable hW hh β y) hv h₄ h₅
  exact (norm_sub_le_norm_sub_add_norm_sub _ (left (mask γ h) (hub W h t) x y) _).trans
    ((add_le_add hl (h₃ h hh t x y)).trans_eq (by ring))

#print axioms physical_cont
#print axioms physical_bound
#print axioms middle_error
end Helmholtz.P1S4Actual
end
