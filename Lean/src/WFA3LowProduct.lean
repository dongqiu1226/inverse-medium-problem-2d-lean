import WFA3Physical

/-! Lemma 4.7. Integrate the product of three finite localized
spectral sums directly. The time maps may depend measurably on
energy and the causal time can be restricted by the weight. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Path
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4Actual
open scoped SchwartzMap Real
namespace Helmholtz.WFA3

set_option maxHeartbeats 600000 in
theorem low_product (Φ : Flow) (a : Point → ℝ)
    (hΦ : Continuous (Function.uncurry Φ))
    (hadd : ∀ s r x, Φ s (Φ r x) = Φ (s+r) x)
    (hrev : ∀ s x, Φ s (flip x) = flip (Φ (-s) x))
    {Z B : Set Phase} (T : ℝ) (hT : 0 ≤ T) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, ∃ E : ℝ, 0 < E ∧ ∀ u, ‖(Φ u z).2‖^2 / a (Φ u z).1 = E)
    {m n : ℝ → Plane → ℝ} (hm : Interfaces.Smoothing m) (hn : Interfaces.Smoothing n)
    (θ β : 𝓢(Plane,ℂ)) (hk : HasCompactSupport (θ : Plane → ℂ))
    (hβ : ∀ y, 2 < ‖y‖ → β y = 0) (R l : ℝ) (hl : 0 < l) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧ 8*d ≤ r ∧ ∀ ε : ℝ, 0 < ε → 8*π*ε < r →
      ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
        (L : ι → Patch B Φ T R l d) (J : κ → Patch B Φ T R l d)
        (N : ν → Patch B Φ T R l d) (z : Phase), z ∈ Z →
      (∀ i, dist (L i).start.pt z ≤ r) → (∀ k, dist (N k).start.pt z ≤ r) →
      ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (p : ℕ), 2 ≤ p → ∀ M A : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (t : α → Times) (w : α → ℂ),
      Measurable t → Measurable w → (∀ u j, |t u j| ≤ T) →
      (∀ u, ‖w u‖ ≤ A*(h^p)⁻¹) → ∀ q v : Signal,
      let g := fun x u => product L J N h x (t u) (w u)
        (first m θ β ε h q) (divided m n θ β ε h v)
      (∀ x, Integrable (g x) μ) ∧ ∃ f : Signal, ⇑f =ᵐ[volume] (fun x => ∫ u, g x u ∂μ) ∧
      ‖f‖ ≤ C*h^M*‖q‖*‖v‖ := by
  obtain ⟨r,d,hr,hd,h₀,h₁⟩ := low_sum Φ a hΦ hadd hrev T hT hz hb he hm hn θ β hk hβ R l hl
  refine ⟨r,d,hr,hd,h₀,?_⟩
  intro ε he₀ hε ι κ ν _ _ _ L J N z hZ hL hN α _ μ _ p hp M A
  obtain ⟨C,hC,hb⟩ := h₁ ε he₀ hε (boxes L J N hZ hL hN) μ p hp M A
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,expand_product L J N hZ hL hN,first_test hm θ β hk he₀,
    divided_test hm hn θ β hk he₀] with h hB hP hq hv t w ht hw ht' hw' q v
  have hfun : (fun x u => product L J N h x (t u) (w u)
      (first m θ β ε h q) (divided m n θ β ε h v)) =
      (fun x u => ∑ a, (boxes L J N hZ hL hN a).term h x (t u) (w u)
        (first m θ β ε h q) (divided m n θ β ε h v)) :=
    funext fun x => funext fun u => hP x _ _ _ _ (hq q) (hv v)
  rw [hfun]
  exact hB (fun _ => t) (fun _ => w) (fun _ => ht) (fun _ => hw)
    (fun _ => ht') (fun _ => hw') q v

#print axioms low_product
end Helmholtz.WFA3
end
