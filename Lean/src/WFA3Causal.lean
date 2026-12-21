import WFA3LowProduct
import WFA3Weight

/-! Lemma 4.7. Use ordinary Lebesgue measure in energy and all
three times, integrating over the outgoing half of the slab. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Path
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4Actual
open scoped SchwartzMap Real
namespace Helmholtz.WFA3

set_option maxHeartbeats 700000 in
theorem causal_product (Φ : Flow) (a : Point → ℝ)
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
      ∀ (ω : ℝ → ℝ), Continuous ω → ∀ a₀ b₀ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ q v : Signal,
      let g := fun x (u : Sample) => product L J N h x u.2 (weight ω h u)
        (first m θ β ε h q) (divided m n θ β ε h v)
      (∀ x, IntegrableOn (g x) (causal a₀ b₀ T)) ∧
      ∃ f : Signal, ⇑f =ᵐ[volume] (fun x => ∫ u in causal a₀ b₀ T, g x u) ∧
      ‖f‖ ≤ C*h^M*‖q‖*‖v‖ := by
  obtain ⟨r,d,hr,hd,h₀,h₁⟩ := low_product Φ a hΦ hadd hrev T hT hz hb he hm hn θ β hk hβ R l hl
  refine ⟨r,d,hr,hd,h₀,?_⟩
  intro ε he₀ hε ι κ ν _ _ _ L J N z hZ hL hN ω hω a₀ b₀ M
  obtain ⟨A,hA,hW⟩ := weight_bound hω a₀ b₀ T
  let S := causal a₀ b₀ T
  have hs : MeasurableSet S := measurable_causal a₀ b₀ T
  let μ := (volume : Measure Sample).restrict S
  letI : IsFiniteMeasure μ := finite_causal a₀ b₀ T
  obtain ⟨C,hC,hb⟩ := h₁ ε he₀ hε L J N z hZ hL hN μ 2 le_rfl M A
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
    with h hB hh hu q v
  let t := S.indicator (Prod.snd : Sample → Times)
  let w := S.indicator (weight ω h)
  have ht (u : Sample) (i : Fin 3) : |t u i| ≤ T := by
    by_cases hU : u ∈ S
    · rw [show t u = u.2 from indicator_of_mem hU _]
      exact abs_le.mpr ⟨hU.1.2.1 i,hU.1.2.2 i⟩
    rw [show t u = 0 from indicator_of_notMem hU _,Pi.zero_apply,abs_zero]
    exact hT
  have hw (u : Sample) : ‖w u‖ ≤ A * (h^2)⁻¹ := by
    by_cases hU : u ∈ S
    · rw [show w u = weight ω h u from indicator_of_mem hU _]
      exact hW h hh (le_of_lt hu) u hU
    rw [show w u = 0 from indicator_of_notMem hU _,norm_zero]
    positivity
  obtain ⟨hi,f,hf,hbound⟩ := hB t w (measurable_snd.indicator hs)
    ((weight_cont hω h).measurable.indicator hs) ht hw q v
  have H (x : Plane) : (fun u => product L J N h x (t u) (w u)
      (first m θ β ε h q) (divided m n θ β ε h v)) =ᵐ[μ]
      (fun u => product L J N h x u.2 (weight ω h u)
        (first m θ β ε h q) (divided m n θ β ε h v)) := by
    filter_upwards [ae_restrict_mem hs] with u hU
    rw [show t u = u.2 from indicator_of_mem hU _,
        show w u = weight ω h u from indicator_of_mem hU _]
  exact ⟨fun x => (hi x).congr (H x), f,
    hf.trans (Eventually.of_forall fun x => integral_congr_ae (H x)), hbound⟩

#print axioms causal_product
end Helmholtz.WFA3
end
