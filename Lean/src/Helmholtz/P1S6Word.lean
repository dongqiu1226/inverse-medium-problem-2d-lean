import Helmholtz.P1S6SymbolOps

/-! Lemma 6.3, lines 2513–2555. Class C. Ordered directional products in the Weyl differential coefficients. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def word : List (Phase E) → (Phase E → F) → Phase E → F
  | [], f => f
  | v :: l, f => fun x => fderiv ℝ (word l f) x v

namespace Moderate
variable {a : ℝ → Phase E → F} {ι : Type}

theorem ordered (ha : Moderate a) (l : List (Phase E)) :
    Moderate (fun N => word l (a N)) := by
  induction l with
  | nil => exact ha
  | cons v l ih => exact ih.direction v

theorem sum (s : Finset ι) (a : ι → ℝ → Phase E → F) (ha : ∀ i, Moderate (a i)) :
    Moderate (fun N x => ∑ i ∈ s, a i N x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact constant 0
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (ha i).add ih

theorem sum_all [Fintype ι] (a : ι → ℝ → Phase E → F) (ha : ∀ i, Moderate (a i)) :
    Moderate (fun N x => ∑ i, a i N x) :=
  sum Finset.univ a ha

#print axioms ordered
#print axioms sum
#print axioms sum_all
end Moderate
#print axioms word
end Helmholtz.Instability.P1Flow

