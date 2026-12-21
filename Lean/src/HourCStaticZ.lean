import HourCStaticCalderon

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}


/-!
Static calculus entry point for the propagation lemma. These five
reference inputs are ordinary symbol products, smooth spectral
functional calculus, Calderón–Vaillancourt and sharp Gårding. The
bounded clock, spectral separation, moving walls, spatial truncation,
finite cover, and iteration are handled inside the proof.
-/
structure ReferenceRules : Prop where
  words : WordExpansion
  adjoints : AdjointProducts
  functional : SymbolExpansion
  bounded : Calderon
  sharp : Sharp

theorem ReferenceRules.classical (ref : ReferenceRules) : ClassicalRules := by
  refine ⟨ref.words.locality,?_⟩
  intro m hm χ p A
  filter_upwards [ref.adjoints.time A,(ref.functional.ordinary ref.bounded).mixed hm p A,ref.sharp.upper hm A p]
    with C h₁ h₂ h₃
  filter_upwards [h₁,h₂,h₃] with h k₁ k₂ k₃ θ s hθ
  exact ⟨k₁ _ _ hθ,k₂ _ _ hθ,k₃ _ _ hθ⟩

theorem ReferenceRules.calculus (ref : ReferenceRules) : P1S4Moving.Calculus :=
  StaticConstruction.calculus ref.classical

#print axioms ReferenceRules.classical
#print axioms ReferenceRules.calculus
end Helmholtz.StaticConstruction
end
