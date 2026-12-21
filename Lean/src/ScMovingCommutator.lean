import ScTubeFamily

/-!
Lemma 4.2, lines 855–872. This is the time-uniform
version of (825) for a finite grid of centers and the whole
nested tube ladder. No commutator estimate enters as input.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {θ d ε : ℝ} {a : ℝ → ℝ}

theorem moving_commutator (api : FreeTestCalculus) {α : ℝ} (hα : 0 < α)
    (C : ℝ) (J₂ : Plane → List Plane → ℝ) (L : Phase ≃L[ℝ] H)
    {ι : Type*} [Fintype ι] (b v : ι → H) (hd : 0 < d)
    (he : ε ∈ Icc (0:ℝ) 1) (N : ℕ) (ha : TubeCutoff θ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ h, 0 < h → h ≤ 1 → phaseScale h ≤ 1 →
      ∀ m : Plane → ℝ, ContDiff ℝ ∞ m → FirstBound m C → (∀ x, α ≤ m x) →
      (∀ e es x, |along (step m e) es x| ≤ J₂ e es * h ^ (-(39/40:ℝ)*(es.length:ℝ))) →
      ∀ p : Weights m, ∀ i : ι, ∀ j ≤ N, ∀ T s : ℝ, T ≤ d → s ∈ Icc 0 T →
      let q := fun z ↦ tubeSymbol a N d ε T (b i) (v i) j s (embedPhase L z)
      Regular q ∧ ∀ A R : Op, kernelAction A (leftPhase h q) →
        kernelAction R (leftPhase h (hamiltonAction m q)) →
        ∃ J : Op, ∀ σ : ℝ, |σ| = 1 → CommutesOnGraph (operator p h) σ h A ((σ:ℂ) • J) ∧
          ‖(σ:ℂ) • J - (σ:ℂ) • R‖ ≤ K*micro h := by
  classical
  choose q hq hdef using fun k : ι × Fin (N+1) ↦ tube_clock L (b k.1) (v k.1) hd
    (layer_positive hd N k.2.val) he ha
  obtain ⟨K,hK,hj⟩ := clock_commutator api hα C J₂ q hq
  refine ⟨K,hK,?_⟩
  intro h hh hu hs m hm hf hp hv p i j hN T s ht hu'
  let k : ι × Fin (N+1) := (i,⟨j,Nat.lt_succ_of_le hN⟩)
  have h₁ := clock_freeze (hq k) (T-s)
  have h₂ := hj h hh hu hs m hm hf hp hv p k (T-s)
  rw [hdef k T s ht hu'] at h₁ h₂
  exact ⟨h₁,h₂⟩

#print axioms moving_commutator

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
