import Helmholtz.P1S4Assemble
import Helmholtz.P1S4Cells

/-! Lemma 4.7, C. Rapid low-low estimate for the actual
divided fields and three filtered kernels. The frequency masks,
the physical support and the large-sample travel tests have been
eliminated from the hypotheses of the integral estimate. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Path
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4LowLow
open scoped SchwartzMap
namespace Helmholtz.P1S4RawProp

set_option maxHeartbeats 600000 in
theorem low (Φ : Flow) (a : Point → ℝ)
    (hΦ : Continuous (Function.uncurry Φ))
    (hadd : ∀ s r x, Φ s (Φ r x) = Φ (s+r) x)
    (hrev : ∀ s x, Φ s (flip x) = flip (Φ (-s) x))
    {Z B : Set Phase} (T : ℝ) (hT : 0 ≤ T) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, ∃ E : ℝ, 0 < E ∧ ∀ u, ‖(Φ u z).2‖^2 / a (Φ u z).1 = E)
    {m n : ℝ → Plane → ℝ} (hm : Interfaces.Smoothing m) (hn : Interfaces.Smoothing n)
    (θ β : 𝓢(Plane,ℂ)) (hk : HasCompactSupport (θ : Plane → ℂ))
    (hβ : ∀ y, 2 < ‖y‖ → β y = 0) (R l : ℝ) (hl : 0 < l) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧ ∀ ρ ε δ : ℝ, 0 < ε → 0 < δ →
      2*ρ + 2*Real.pi*(2*ε+δ) ≤ r → ∀ Ω : Set Plane, IsCompact Ω →
      tsupport (θ : Plane → ℂ) ⊆ Ω →
      ∀ {ι : Type} [Fintype ι] (K : ι → Config Z B Ω Φ T R l d r ρ),
      ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ],
      ∀ S : Set Plane, IsCompact S → ∀ p : ℕ, 2 ≤ p → ∀ M A : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (q v f : Signal) (g : Plane → α → ℂ),
      (∀ᵐ x ∂volume, f x = S.indicator (fun y => ∫ a, g y a ∂μ) x) →
      (∀ᵐ x ∂volume.restrict S, Integrable (g x) μ ∧ ∀ᵐ b ∂μ,
        ∃ (i : ι) (t : Times) (c : ℂ), (∀ j, |t j| ≤ T) ∧ ‖c‖ ≤ A*(h^p)⁻¹ ∧
        g x b = (K i).value h x t c (first m θ β ε h q) (divided m n θ β ε h v)) →
      ‖f‖ ≤ C*h^M*‖q‖*‖v‖ := by
  obtain ⟨r,hr,h₁⟩ := P1S4Box.integrated Φ a hΦ hadd hrev T hz hb he hm hn θ β hk hβ
  obtain ⟨d,hw⟩ := window hΦ R T hl hr
  refine ⟨r,d,hr,hw.1,?_⟩
  intro ρ ε δ he₀ hd hsmall Ω hΩ hi ι _ K α _ μ _ S hs p hp M A
  obtain ⟨A',_,h₂⟩ := assemble K hw hT hl hr hΩ _ hi hp A
  obtain ⟨D,_,h₃⟩ := h₂ (order M (5*p))
  obtain ⟨C,hC,h₄⟩ := h₁ ρ ε δ he₀ hd hsmall μ S hs (5*p) (by omega) M A' D
  refine ⟨C,hC,?_⟩
  filter_upwards [h₃,h₄] with h h₅ h₆ q v f g hrep hg
  apply h₆ q v f g hrep
  filter_upwards [hg] with x hx
  refine ⟨hx.1,?_⟩
  filter_upwards [hx.2] with b hb'
  obtain ⟨i,t,c,ht,hc,hg'⟩ := hb'
  obtain ⟨F,hF⟩ := h₅ i x t ht c hc
  exact ⟨F,hg'.trans (hF _ _)⟩

#print axioms low
end Helmholtz.P1S4RawProp
end
