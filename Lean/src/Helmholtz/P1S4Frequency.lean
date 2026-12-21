import Helmholtz.P1Path

/-! Lemma 4.7, lines 1174–1197, C. A quantitative dichotomy for
pairs of momentum supports. The kernels use the Mathlib cycle-frequency
transform. The flow uses angular momentum, hence the factor 2π. -/
noncomputable section
open Helmholtz.P1Path
namespace Helmholtz.P1S4Frequency

def box (h ρ : ℝ) (p ξ : Point) : Prop := ‖p - (2*Real.pi*h) • ξ‖ ≤ ρ

theorem separation {h ρ ε δ r : ℝ} (hh : 0 < h)
    (hsmall : 2*ρ + 2*Real.pi*(2*ε+δ) ≤ r)
    {p q ξ η : Point} (hp : box h ρ p ξ) (hq : box h ρ q η)
    (hfar : r < ‖p-q‖) : (2*ε+δ)/h ≤ ‖ξ-η‖ := by
  let c := 2*Real.pi*h
  have h : ‖p-q‖ ≤ ρ + c*‖ξ-η‖ + ρ := by
    calc
      _ = ‖(p-c • ξ) + c • (ξ-η) + -(q-c • η)‖ := by rw [smul_sub]; congr 1; abel
      _ ≤ ‖(p-c • ξ) + c • (ξ-η)‖ + ‖-(q-c • η)‖ := norm_add_le _ _
      _ ≤ (‖p-c • ξ‖ + ‖c • (ξ-η)‖) + ‖q-c • η‖ := by
        rw [norm_neg]
        exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by
        rw [norm_smul,Real.norm_of_nonneg (by unfold c; positivity)]
        exact add_le_add (add_le_add hp le_rfl) hq
  apply (div_le_iff₀ hh).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*Real.pi)
  unfold c at h
  linarith only [hfar,h,hsmall]

theorem opposition {h ρ ε δ r : ℝ} (hh : 0 < h)
    (hsmall : 2*ρ + 2*Real.pi*(2*ε+δ) ≤ r)
    {p q ξ η : Point} (hp : box h ρ p ξ) (hq : box h ρ q η)
    (hfar : r < ‖p+q‖) : (2*ε+δ)/h ≤ ‖ξ+η‖ := by
  have hn : box h ρ (-q) (-η) := by
    unfold box
    rw [smul_neg,show -q - -((2*Real.pi*h) • η) = -(q - (2*Real.pi*h) • η) by abel,norm_neg]
    exact hq
  simpa only [sub_neg_eq_add] using
    separation hh hsmall hp hn (by rwa [sub_neg_eq_add])

def misses (Ψ : Fin 3 → Flow) (t : Times) (w : Ends) (r : ℝ) : Prop :=
  r < dist (Ψ 0 (-t 0) (w 0)) (w 1) ∨
  r < dist (Ψ 1 (t 1) (w 2)) (w 3) ∨
  r < dist (Ψ 2 (-t 2) (w 4)) (w 5)

theorem alternatives (Φ : Flow) (n : Point → ℝ)
    (hΦ : Continuous (Function.uncurry Φ))
    (hadd : ∀ s r x, Φ s (Φ r x) = Φ (s+r) x)
    (hrev : ∀ s x, Φ s (flip x) = flip (Φ (-s) x))
    {Z B : Set Phase} (T : ℝ) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, ∃ E : ℝ, 0 < E ∧ ∀ u, ‖(Φ u z).2‖^2 / n (Φ u z).1 = E) :
    ∃ r : ℝ, 0 < r ∧ ∀ z t w, (z,t,w) ∈ trials Z B T →
      dist (w 0) z ≤ r → dist (w 4) z ≤ r →
      dist (w 1).1 (w 2).1 ≤ r → dist (w 3).1 (w 5).1 ≤ r →
      ∀ Ψ : Fin 3 → Flow,
      (∀ j u, |u| ≤ T → ∀ p ∈ B, dist (Φ u p) (Ψ j u p) ≤ r) →
      ∀ h ρ ε δ : ℝ, 0 < h → 2*ρ + 2*Real.pi*(2*ε+δ) ≤ r →
        misses Ψ t w r ∨
        (∀ ξ η, box h ρ (w 1).2 ξ → box h ρ (w 2).2 η → (2*ε+δ)/h ≤ ‖ξ-η‖) ∨
        (∀ ξ η, box h ρ (w 3).2 ξ → box h ρ (w 5).2 η → (2*ε+δ)/h ≤ ‖ξ+η‖) := by
  obtain ⟨r,hr,hmiss⟩ := one_leg_misses Φ n hΦ hadd hrev T hz hb he
  refine ⟨r,hr,?_⟩
  intro z t w hw h0 h4 h12 h35 Ψ hΨ h ρ ε δ hh hs
  rcases lt_or_ge r ‖(w 1).2-(w 2).2‖ with h1|h1
  · exact .inr (.inl (fun _ _ hx hy => separation hh hs hx hy h1))
  rcases lt_or_ge r ‖(w 3).2+(w 5).2‖ with h2|h2
  · exact .inr (.inr (fun _ _ hx hy => opposition hh hs hx hy h2))
  exact .inl (hmiss z t w hw h0 h4 (transfer_constraint h12 h1) (test_constraint h35 h2) Ψ hΨ)

#print axioms separation
#print axioms opposition
#print axioms alternatives
end Helmholtz.P1S4Frequency
end
