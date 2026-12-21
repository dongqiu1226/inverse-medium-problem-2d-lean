import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.Positivity

/-! Lemma 6.3, lines 2513–2555. The classical input is Lee,
Introduction to Smooth Manifolds, 2nd ed., Theorem 9.12 and Lemma 9.19,
doi:10.1007/978-1-4419-9982-5. The escape criterion is stated in a
finite-dimensional normed space. Its verification is class C. -/
noncomputable section
open Set
open scoped ContDiff
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def NoEscape (v : E → E) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ u : ℝ → E,
    (∀ t ∈ Ico 0 T, HasDerivAt u (v (u t)) t) →
    ∃ R : ℝ, ∀ t ∈ Ico 0 T, ‖u t‖ ≤ R

/-- Named classical input, never asserted as an axiom. -/
def LeeFlow (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ v : E → E, ContDiff ℝ ∞ v → NoEscape v → NoEscape (-v) →
    ∃ φ : ℝ → E → E, ContDiff ℝ ∞ (Function.uncurry φ) ∧ (∀ x, φ 0 x = x) ∧
      ∀ t x, HasDerivAt (fun s => φ s x) (v (φ t x)) t

theorem no_escape {v : E → E} {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (h : ∀ x, ‖v x‖ ≤ K * ‖x‖ + B) : NoEscape v := by
  intro T _ u hu
  refine ⟨gronwallBound ‖u 0‖ K B T,fun t ht => ?_⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) := hu s ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hp := norm_le_gronwallBound_of_norm_deriv_right_le
    (f:=u) (f':=v ∘ u)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    le_rfl (fun s _ => h (u s)) t ⟨ht.1,le_rfl⟩
  rw [sub_zero] at hp
  exact hp.trans (gronwallBound_mono (norm_nonneg _) hB hK ht.2.le)

theorem solve_linear [FiniteDimensional ℝ E] (lee : LeeFlow E) {v : E → E} {K B : ℝ}
    (hv : ContDiff ℝ ∞ v) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (h : ∀ x, ‖v x‖ ≤ K * ‖x‖ + B) :
    ∃ φ : ℝ → E → E, ContDiff ℝ ∞ (Function.uncurry φ) ∧ (∀ x, φ 0 x = x) ∧
      ∀ t x, HasDerivAt (fun s => φ s x) (v (φ t x)) t := by
  apply lee v hv (no_escape hK hB h)
  exact no_escape hK hB fun x => by rw [Pi.neg_apply,norm_neg]; exact h x

#print axioms NoEscape
#print axioms LeeFlow
#print axioms no_escape
#print axioms solve_linear
end Helmholtz.Instability.P1Flow

