import Helmholtz.P1S4Both
import Helmholtz.P1S4Box

/-! Lemma 4.7, C. Low-low term with actual coefficients, cutoffs
and low-pass multipliers. The remaining hypotheses concern the
three spectrally localized propagators. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Path
open Helmholtz.P1S4Budget Helmholtz.P1S4LowLow
open scoped SchwartzMap
namespace Helmholtz.P1S4Box

theorem supports (m n : ℝ → Plane → ℝ) (θ β : 𝓢(Plane,ℂ)) (ε h : ℝ)
    (q v : Signal) :
    (∀ a, first m θ β ε h q a ≠ 0 → a ∈ tsupport (θ : Plane → ℂ)) ∧
    (∀ y, divided m n θ β ε h v y ≠ 0 → y ∈ tsupport (θ : Plane → ℂ)) := by
  constructor
  · intro x hx
    refine subset_tsupport _ ?_
    change θ x ≠ 0
    intro h
    exact hx (by simp [first,h])
  · intro x hx
    refine subset_tsupport _ ?_
    change θ x ≠ 0
    intro h
    exact hx (by simp [divided,factor,formula,h])

set_option maxHeartbeats 600000 in
theorem integrated (Φ : Flow) (a : Point → ℝ)
    (hΦ : Continuous (Function.uncurry Φ))
    (hadd : ∀ s r x, Φ s (Φ r x) = Φ (s+r) x)
    (hrev : ∀ s x, Φ s (flip x) = flip (Φ (-s) x))
    {Z B : Set Phase} (T : ℝ) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, ∃ E : ℝ, 0 < E ∧ ∀ u, ‖(Φ u z).2‖^2 / a (Φ u z).1 = E)
    {m n : ℝ → Plane → ℝ} (hm : Interfaces.Smoothing m) (hn : Interfaces.Smoothing n)
    (θ β : 𝓢(Plane,ℂ)) (hk : HasCompactSupport (θ : Plane → ℂ))
    (hβ : ∀ y, 2 < ‖y‖ → β y = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ ε δ : ℝ, 0 < ε → 0 < δ → 2*ρ + 2*Real.pi*(2*ε+δ) ≤ r →
      ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ],
      ∀ S : Set Plane, IsCompact S → ∀ (p : ℕ), 1 ≤ p → ∀ M A D : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (q v f : Signal) (g : Plane → α → ℂ),
      (∀ᵐ x ∂volume, f x = S.indicator (fun y => ∫ a, g y a ∂μ) x) →
      (∀ᵐ x ∂volume.restrict S, Integrable (g x) μ ∧ ∀ᵐ b ∂μ,
        ∃ d : Piece Z B T Φ (tsupport (θ : Plane → ℂ)) r h ρ (A*(h^p)⁻¹) (D*h^(order M p)),
        g x b = d.value (first m θ β ε h q) (divided m n θ β ε h v)) →
      ‖f‖ ≤ C*h^M*‖q‖*‖v‖ := by
  obtain ⟨r,hr,h₁⟩ := estimate (Ω:=tsupport (θ : Plane → ℂ)) Φ a hΦ hadd hrev T hz hb he
  refine ⟨r,hr,?_⟩
  intro ρ ε δ he₀ hd hsmall α _ μ _ S hs p hp M A D
  obtain ⟨A₀,D₀,ha₀,hd₀,h₂⟩ := both hm hn θ β hk hβ he₀ hd (order M p)
  let A' := max A A₀
  let D' := max D D₀
  have ha : 0 ≤ A' := ha₀.trans (le_max_right _ _)
  have hd' : 0 ≤ D' := hd₀.trans (le_max_right _ _)
  refine ⟨Real.sqrt (volume.real S) * μ.real univ * A'^5 * D',by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),h₂] with h hh h₀ h₃ q v f g hrep hg
  have hh' : 0 < h := hh
  have hone := (show h < 1 from h₀).le
  obtain ⟨hq,hv⟩ := h₃ p hp A' D' (le_max_right _ _) (le_max_right _ _) q v
  obtain ⟨hq',hv'⟩ := supports m n θ β ε h q v
  have H := h₁ h ρ ε δ _ _ _ _ hh' hsmall (by positivity) (by positivity) _ _ hq hv hq' hv'
  have hi : ∀ᵐ x ∂volume.restrict S,
      Integrable (g x) μ ∧ ∀ᵐ b ∂μ, ‖g x b‖ ≤ A'^5*D'*h^M*‖q‖*‖v‖ := by
    filter_upwards [hg] with x hx
    refine ⟨hx.1,?_⟩
    filter_upwards [hx.2] with b hb'
    obtain ⟨d,heq⟩ := hb'
    rw [heq]
    have H' := H (d.enlarge (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    exact H'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (losses hh' hone ha hd' p M) (norm_nonneg _)) (norm_nonneg _))
  exact (output μ hs f g hrep (C:=A'^5*D'*h^M*‖q‖*‖v‖) (by positivity) hi).trans_eq (by ring)

#print axioms supports
#print axioms integrated
end Helmholtz.P1S4Box
end
