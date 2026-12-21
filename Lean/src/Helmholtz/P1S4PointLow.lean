import Helmholtz.P1S4PhysicalBox

/-! Lemma 4.7, C. A pointwise rapid estimate for a finite
family of unmasked three-leg integrals. This selects the spatial
region and the mask width in the earlier unmasked theorem. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Path
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget
open scoped SchwartzMap Real
namespace Helmholtz.P1S4Actual

theorem low_point (Φ : Flow) (a : Point → ℝ)
    (hΦ : Continuous (Function.uncurry Φ))
    (hadd : ∀ s r x, Φ s (Φ r x) = Φ (s+r) x)
    (hrev : ∀ s x, Φ s (flip x) = flip (Φ (-s) x))
    {Z B : Set Phase} (T : ℝ) (hT : 0 ≤ T) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, ∃ E : ℝ, 0 < E ∧ ∀ u, ‖(Φ u z).2‖^2 / a (Φ u z).1 = E)
    {m n : ℝ → Plane → ℝ} (hm : Interfaces.Smoothing m) (hn : Interfaces.Smoothing n)
    (θ β : 𝓢(Plane,ℂ)) (hk : HasCompactSupport (θ : Plane → ℂ))
    (hβ : ∀ y, 2 < ‖y‖ → β y = 0) (R l : ℝ) (hl : 0 < l) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧ 8*d ≤ r ∧ ∀ ε : ℝ, 0 < ε → 8*π*ε < r →
      ∀ {ι : Type} [Fintype ι] (K : ι → PhysicalBox Z B Φ T R l d r),
      ∀ (p : ℕ), 2 ≤ p → ∀ M A : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i x (t : Times) (α : ℂ), (∀ j, |t j| ≤ T) →
      ‖α‖ ≤ A*(h^p)⁻¹ → ∀ q v : Signal,
      ‖(K i).term h x t α (first m θ β ε h q) (divided m n θ β ε h v)‖ ≤
        C*h^M*‖q‖*‖v‖ := by
  obtain ⟨r,d,hr,hd,h₀,h₁⟩ := unmasked Φ a hΦ hadd hrev T hT hz hb he hm hn θ β hk hβ R l hl
  refine ⟨r,d,hr,hd,h₀,?_⟩
  intro ε he₀ hε ι _ K p hp M A
  let δ := (r-8*π*ε)/(4*π)
  have hp' := Real.pi_pos
  have hd' : 0 < δ := div_pos (sub_pos.mpr hε) (by positivity)
  have hsmall : 2*(2*d)+2*π*(2*ε+δ) ≤ r := by
    rw [mul_add (2*π),show 2*π*δ = (r-8*π*ε)/2 by unfold δ; field_simp; ring]
    linarith
  let S := tsupport (θ : Plane → ℂ)
  let Ω := PhysicalBox.region S R d
  have hΩ : IsCompact Ω := hk.isCompact.union (isCompact_closedBall _ _)
  exact h₁ (2*d) ε δ he₀ hd' hsmall Ω hΩ subset_union_left
    (fun i => (K i).config hd S) (fun i => (K i).prepared hd S) p hp M A

#print axioms low_point
end Helmholtz.P1S4Actual
end
