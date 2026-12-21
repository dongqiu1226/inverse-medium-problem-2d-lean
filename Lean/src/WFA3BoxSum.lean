import Helmholtz.P1S4LowIntegral

/-! Lemma 4.7, lines 1155–1197. Integrate the finite collection
of physical terms as a single signal. The box family is fixed
before the small parameter and may use different time maps. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Path
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4Actual
open scoped SchwartzMap Real
namespace Helmholtz.WFA3

theorem sum_signal {ι α : Type} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    (g : ι → Plane → α → ℂ) (D : ℝ)
    (hg : ∀ i, (∀ x, Integrable (g i x) μ) ∧ ∃ f : Signal,
      ⇑f =ᵐ[volume] (fun x => ∫ z, g i x z ∂μ) ∧ ‖f‖ ≤ D) :
    (∀ x, Integrable (fun z => ∑ i, g i x z) μ) ∧ ∃ f : Signal,
    ⇑f =ᵐ[volume] (fun x => ∫ z, ∑ i, g i x z ∂μ) ∧ ‖f‖ ≤ Fintype.card ι * D := by
  classical
  choose F hF hB using fun i => (hg i).2
  refine ⟨fun x => integrable_finsetSum _ (fun i _ => (hg i).1 x), ∑ i, F i, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ F, eventually_all.mpr hF] with x hx he
    rw [hx,integral_finsetSum _ (fun i _ => (hg i).1 x)]
    exact Finset.sum_congr rfl fun i _ => he i
  · refine (norm_sum_le _ _).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hB i))

theorem low_sum (Φ : Flow) (a : Point → ℝ)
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
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (t : ι → α → Times) (w : ι → α → ℂ),
      (∀ i, Measurable (t i)) → (∀ i, Measurable (w i)) →
      (∀ i z j, |t i z j| ≤ T) → (∀ i z, ‖w i z‖ ≤ A*(h^p)⁻¹) → ∀ q v : Signal,
      let g := fun x z => ∑ i, (K i).term h x (t i z) (w i z)
        (first m θ β ε h q) (divided m n θ β ε h v)
      (∀ x, Integrable (g x) μ) ∧ ∃ f : Signal, ⇑f =ᵐ[volume] (fun x => ∫ z, g x z ∂μ) ∧
      ‖f‖ ≤ C*h^M*‖q‖*‖v‖ := by
  obtain ⟨r,d,hr,hd,h₀,h₁⟩ := low_integral Φ a hΦ hadd hrev T hT hz hb he hm hn θ β hk hβ R l hl
  refine ⟨r,d,hr,hd,h₀,?_⟩
  intro ε he₀ hε ι _ K α _ μ _ p hp M A
  obtain ⟨C,hC,hb⟩ := h₁ ε he₀ hε K μ p hp M A
  refine ⟨Fintype.card ι * C,by positivity,?_⟩
  filter_upwards [hb] with h hB t w ht hw ht' hw' q v
  simpa only [mul_assoc] using sum_signal μ (fun i x z => (K i).term h x (t i z) (w i z)
    (first m θ β ε h q) (divided m n θ β ε h v)) (C*h^M*‖q‖*‖v‖)
    (fun i => hB i _ _ (ht i) (hw i) (ht' i) (hw' i) q v)

#print axioms sum_signal
#print axioms low_sum
end Helmholtz.WFA3
end
