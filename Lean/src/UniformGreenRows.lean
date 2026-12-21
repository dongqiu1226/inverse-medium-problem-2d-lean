import GreenComparison

/- Paper, Lemma 4.5, local product-row step. The point-source kernels
are quantified after the choice of smoothing. The reference estimate
is requested only at the original coefficients. This is a conditional
PDE deduction, not the full spectral measure identification. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.LocalResolvent
open Virial

theorem smoothed_rows {S : Set Density} {A C R ρ β : ℝ}
    (hA : 0 < A) (hβ : 1/2 < β) (hρ : R < ρ)
    (hS : S.Nonempty) (hc : ∀ m ∈ S, Coefficient m C) (hf : ∀ m ∈ S, flatOutside m R)
    (hl : ∀ m ∈ boundedClosure S C R, leaves m R) :
    ∃ T h₀ : ℝ, 0 < T ∧ 0 < h₀ ∧
      ∀ h ∈ Ioc (0:ℝ) h₀, ∃ N : Density → Density,
        (∀ m ∈ S, ContDiff ℝ ∞ (N m) ∧ Coefficient (N m) C ∧ flatOutside (N m) ρ ∧
          C1Close m (N m) (C*h^β) ∧ (∀ z, |N m z-m z| ≤ C*(h^β)^2) ∧
          ∀ X P : ℝ → Plane, solves (N m) X P → ∀ a b : ℝ,
            energy (N m) X P a = 1 → ‖X a‖ ≤ ρ → T ≤ |b-a| → ρ < ‖X b‖) ∧
        ∀ m₁ ∈ S, ∀ m₂ ∈ S, referenceBound m₁ h ρ A → referenceBound m₂ h ρ A →
        ∀ (lam₁ lam₂ : ℂ) (u v p q : Plane → Wave),
          poleRows m₁ h ρ lam₁ u → poleRows (N m₁) h ρ lam₁ v →
          poleRows m₂ h ρ lam₂ p → poleRows (N m₂) h ρ lam₂ q →
          ∀ x ∈ closedBall (0:Plane) ρ,
            rowConclusion ρ ((A*C)*h^(2*β-1)) (u x) (v x) (p x) (q x) := by
  classical
  obtain ⟨T,H,ht,hH,hs⟩ := smooth_response hA hβ hρ hS hc hf hl
  refine ⟨T,H,ht,hH,?_⟩
  intro h hh
  have hsel := fun m hm => hs m hm h hh
  choose! N hN using hsel
  refine ⟨N,?_,?_⟩
  · intro m hm
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hN m hm
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  intro m₁ h₁ m₂ h₂ hr₁ hr₂ lam₁ lam₂ u v p q hu hv hp hq
  have hC := (hc m₁ h₁).cp
  have hpos := hh.1
  exact common_rows (by positivity) hu hv hp hq
    ((hN m₁ h₁).2.2.2.2.2.2 hr₁) ((hN m₂ h₂).2.2.2.2.2.2 hr₂)

#print axioms smoothed_rows
end Helmholtz.Concentration.LocalResolvent
end
