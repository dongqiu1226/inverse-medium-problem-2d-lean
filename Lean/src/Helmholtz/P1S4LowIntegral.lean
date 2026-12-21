import Helmholtz.P1S4PointLow
import Helmholtz.P1S4TermIntegral

/-! Lemma 4.7, C. The genuine low-low integral defines an L²
signal with rapid norm decay, uniformly in the finite collection,
time maps, polynomial weights and both test vectors. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Path
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget
open scoped SchwartzMap Real
namespace Helmholtz.P1S4Actual

theorem low_integral (Φ : Flow) (a : Point → ℝ)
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
      ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (p : ℕ), 2 ≤ p → ∀ M A : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i (t : α → Times) (w : α → ℂ), Measurable t → Measurable w →
      (∀ z j, |t z j| ≤ T) → (∀ z, ‖w z‖ ≤ A*(h^p)⁻¹) → ∀ q v : Signal,
      let g := fun x z => (K i).term h x (t z) (w z) (first m θ β ε h q) (divided m n θ β ε h v)
      (∀ x, Integrable (g x) μ) ∧ ∃ f : Signal, ⇑f =ᵐ[volume] (fun x => ∫ z, g x z ∂μ) ∧
      ‖f‖ ≤ C*h^M*‖q‖*‖v‖ := by
  obtain ⟨r,d,hr,hd,h₀,h₁⟩ := low_point Φ a hΦ hadd hrev T hT hz hb he hm hn θ β hk hβ R l hl
  refine ⟨r,d,hr,hd,h₀,?_⟩
  intro ε he₀ hε ι _ K α _ μ _ p hp M A
  obtain ⟨C,hC,hb⟩ := h₁ ε he₀ hε K p hp M A
  refine ⟨Real.sqrt (volume.real (Metric.closedBall (0:Plane) (R+d))) * μ.real univ * C,
    by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hb,first_test hm θ β hk he₀,divided_test hm hn θ β hk he₀,
    eventually_all.mpr (fun i => (K i).term_integral (α:=α))] with
    h hh hB hq hv hI i t w ht hw hT' hA q v
  have hp' : 0 < h := hh
  obtain ⟨hi,f,hf,he'⟩ := hI i _ _ (hq q) (hv v) μ t w ht hw (C*h^M*‖q‖*‖v‖)
    (by positivity) (fun x z => hB i x (t z) (w z) (hT' z) (hA z) q v)
  exact ⟨hi,f,hf,he'.trans_eq (by ring)⟩

#print axioms low_integral
end Helmholtz.P1S4Actual
end
