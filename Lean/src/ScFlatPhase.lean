import ScClockCommutator
import ScFittedChain

/-!
Lemma 4.2, lines 855–888. The product phase space in
the compactness argument has the maximum norm. The moving
Euclidean tubes use an expanding linear identification. The
discard threshold in the product norm is not weakened.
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

def rectification (L : Phase ≃L[ℝ] H) := 1+‖L.symm.toContinuousLinearMap‖
def embedPhase (L : Phase ≃L[ℝ] H) : Phase →L[ℝ] H :=
  rectification L • L.toContinuousLinearMap
def lowerPhase (L : Phase ≃L[ℝ] H) : H →L[ℝ] Phase :=
  (rectification L)⁻¹ • L.symm.toContinuousLinearMap

variable (L : Phase ≃L[ℝ] H)

theorem rectification_pos : 0 < rectification L := by
  unfold rectification
  positivity

theorem lower_embed (z : Phase) : lowerPhase L (embedPhase L z) = z := by
  change (rectification L)⁻¹ • L.symm (rectification L • L z) = z
  rw [map_smul,L.symm_apply_apply,inv_smul_smul₀ (rectification_pos L).ne']

theorem embed_lower (z : H) : embedPhase L (lowerPhase L z) = z := by
  change rectification L • L ((rectification L)⁻¹ • L.symm z) = z
  rw [map_smul,L.apply_symm_apply,smul_inv_smul₀ (rectification_pos L).ne']

theorem expand_phase (z : Phase) : ‖z‖ ≤ ‖embedPhase L z‖ := by
  change ‖z‖ ≤ ‖rectification L • L z‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (rectification_pos L)]
  have he : ‖L.symm (L z)‖ ≤ ‖L.symm.toContinuousLinearMap‖*‖L z‖ :=
    L.symm.toContinuousLinearMap.le_opNorm _
  rw [L.symm_apply_apply] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (norm_nonneg _))

theorem lower_norm (z : H) : ‖lowerPhase L z‖ ≤ ‖z‖ := by
  simpa only [embed_lower] using expand_phase L (lowerPhase L z)

theorem lifted_discard {x y v : Phase} {d ε T : ℝ}
    (he : discardDist d ε < ‖x-y+T • v‖) :
    discardDist d ε < ‖embedPhase L x-embedPhase L y+T • embedPhase L v‖ := by
  simpa only [map_add,map_sub,map_smul] using he.trans_le (expand_phase L _)

def liftedField (m : Fn) (σ : ℝ) (z : H) :=
  embedPhase L (signedField m σ (lowerPhase L z))

theorem near_lifted {m : Fn} {σ ε r : ℝ} {y v : Phase}
    (he : ∀ w : Phase, ‖w-y‖ ≤ r →
      ‖embedPhase L‖*‖signedField m σ w - v‖ ≤ ε)
    (z : H) (hz : ‖z-embedPhase L y‖ ≤ r) :
    ‖liftedField L m σ z - embedPhase L v‖ ≤ ε := by
  have hw := (lower_norm L (z-embedPhase L y)).trans hz
  rw [map_sub,lower_embed] at hw
  unfold liftedField
  rw [← map_sub]
  exact ((embedPhase L).le_opNorm _).trans (he _ hw)

/-- The same directional derivative as `transport` on the product phase
space. Its maximum norm does not come from an inner product. -/
def phaseTransport (Y : Phase → Phase) (q : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) :=
  deriv (fun t => q t (z + (t-s) • Y z)^2) s

theorem transport_pull (m : Fn) (σ : ℝ) (q : ℝ → H → ℝ) (s : ℝ) (z : Phase) :
    phaseTransport (signedField m σ) (fun t w ↦ q t (embedPhase L w)) s z =
      transport (liftedField L m σ) q s (embedPhase L z) := by
  simp only [phaseTransport,transport,liftedField,lower_embed,map_add,map_smul]

#print axioms rectification_pos
#print axioms lower_embed
#print axioms embed_lower
#print axioms expand_phase
#print axioms lower_norm
#print axioms lifted_discard
#print axioms near_lifted
#print axioms transport_pull

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
