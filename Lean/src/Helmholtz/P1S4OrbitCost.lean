import Helmholtz.P1S4Bulk
import Helmholtz.P1S4TransferSmooth

/-! Lemma 4.4, C. The smooth functional calculus comparison
reduces to weighted L² estimates on the free resolvent orbit.
The constant does not depend on the center or on the wave number. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution
open scoped Real SchwartzMap
namespace Helmholtz.P1S4Resolvent

variable {p : Plane} {m n : Plane → ℝ} {h c C : ℝ} {f : State} {D E : ℝ}
variable (L : Model m h c C) (N : Model n h c C)

def Weighted (p : Plane) (u : State) (D : ℝ) :=
  Moment p u D ∧ Moment p (N.reference u) D

def Orbit (p : Plane) (u : State) (D : ℝ) :=
  ∀ τ : ℝ, Weighted N p (wave N.J τ u) (D*(1+‖τ‖))

theorem bulk_nonneg (hc : 0 < c) (C : ℝ) : 0 ≤ bulkCost c C := by
  unfold bulkCost
  positivity

theorem Model.adjoint : IsSelfAdjoint L.J := (star_eq_adjoint _).trans L.self_J

theorem Model.smooth_diff (g : 𝓢(ℝ,ℂ)) (hf : Orbit N p f D)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hm : ∀ x, |m x-n x| ≤ E*‖x-p‖) :
    ‖P1S4Evolution.smooth N.J g f - P1S4Evolution.smooth L.J g f‖ ≤ price g * (bulkCost c C * E) * D := by
  have hb := bulk_nonneg L.lower C
  apply comparison L.adjoint N.adjoint _ _ (by positivity) hd
  intro t
  rw [sub_apply,norm_sub_rev]
  refine (L.bulk N (hf t).1 (hf t).2 he hm).trans_eq ?_
  ring

#print axioms bulk_nonneg
#print axioms Model.adjoint
#print axioms Model.smooth_diff
end Helmholtz.P1S4Resolvent
end
