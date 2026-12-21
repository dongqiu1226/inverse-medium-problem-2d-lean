import Helmholtz.P1S4MomentumDiff

/-! Lemma 4.4, C. A weighted comparison on the reference
state, for uniformly elliptic but otherwise arbitrary media.
The reference resolvent sees all frequencies. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces
open scoped Real
namespace Helmholtz.P1S4Resolvent

variable {p : Plane} {m n : Plane → ℝ} {h c C : ℝ} {f : State} {D E : ℝ}
variable (L : Model m h c C) (N : Model n h c C)

def bulkCost (c C : ℝ) := Real.sqrt C * c⁻¹ * (1 / Real.sqrt c + 1) + 1 / Real.sqrt c

theorem Model.mass_diff (hf : Moment p f D) (he : 0 ≤ E)
    (hm : ∀ x, |m x-n x| ≤ E*‖x-p‖) :
    ‖(L.M - N.M) f‖ ≤ (E/Real.sqrt c)*D := by
  have hc := L.lower
  refine hf.multiply L.mass N.mass (by positivity) ?_
  intro x
  exact (sqrt_diff hc (L.bounds x).1 (N.bounds x).1).trans
    ((div_le_div_of_nonneg_right (hm x) (Real.sqrt_nonneg c)).trans_eq (by ring))

theorem Model.error_bound (hf : Moment p f D) (hg : Moment p (N.reference f) D)
    (he : 0 ≤ E) (hm : ∀ x, |m x-n x| ≤ E*‖x-p‖) :
    ‖L.error N f‖ ≤ (1/Real.sqrt c + 1) * E * D := by
  have hv : ‖(L.V - N.V) (N.reference f)‖ ≤ E*D := by
    refine hg.multiply L.potential N.potential he ?_
    intro x
    rw [show C - m x - (C - n x) = n x - m x by ring,abs_sub_comm]
    exact hm x
  exact (norm_add_le _ _).trans
    ((add_le_add (L.mass_diff N hf he hm) hv).trans_eq (by ring))

theorem Model.bulk (hf : Moment p f D) (hg : Moment p (N.reference f) D)
    (he : 0 ≤ E) (hm : ∀ x, |m x-n x| ≤ E*‖x-p‖) :
    ‖L.J f - N.J f‖ ≤ bulkCost c C * E * D := by
  have hc := L.lower
  have hu := L.error_bound N hf hg he hm
  have hv := L.mass_diff N hg he hm
  rw [L.difference N]
  have h₁ := (L.M.le_opNorm (L.R (L.error N f))).trans (mul_le_mul L.hM
    ((L.R.le_opNorm _).trans (mul_le_mul L.norm_R hu (norm_nonneg _) (by positivity)))
    (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans ((add_le_add h₁ hv).trans_eq ?_)
  unfold bulkCost
  ring

#print axioms Model.mass_diff
#print axioms Model.error_bound
#print axioms Model.bulk
end Helmholtz.P1S4Resolvent
end
