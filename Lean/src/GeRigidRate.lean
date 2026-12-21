import GeRigidRegular

/-!
Lemma 5.3, lines 1568–1571. Classification C.
Differentiate with respect to the first endpoint in arclength, fixing
the second endpoint. The time difference is smooth even at grazing.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

open Helmholtz.Paper.WKB (horizontal vertical)
open Helmholtz.Concentration.BTwo.Ge (NearC)

variable {b s t u : ℝ} {F : Traces} {m n : Index}

theorem rate_first (h : DifferentiableAt ℝ (Function.uncurry F) (s,t)) :
    HasDerivAt (fun x ↦ F x t) (entryRate F s t) s :=
  (horizontal h).differentiableAt.hasDerivAt

theorem rate_last (h : DifferentiableAt ℝ (Function.uncurry F) (s,t)) :
    HasDerivAt (F s) (exitRate F s t) t :=
  (vertical h).differentiableAt.hasDerivAt

theorem rate_regular (h : NearC 2 (Function.uncurry F) (s,t)) :
    ContDiffAt ℝ 1 (Function.uncurry (entryRate F)) (s,t) := by
  have hv := (h.axis_at (n := 1) (1,0) le_rfl).at_point
  apply hv.congr_of_eventuallyEq
  filter_upwards [h] with q hq
  exact (horizontal (H := F) (s := q.1) (θ := q.2)
    (hq.differentiableAt (by norm_num))).deriv

theorem rate_joint (h : ContDiff ℝ 2 (Function.uncurry F)) :
    Continuous (Function.uncurry (entryRate F)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,t⟩
  exact (rate_regular (F := F) (NearC.of_contDiff h (s,t))).continuousAt

theorem Away.germ (ha : Away b n) (he : boundaryPoint b s ≠ boundaryPoint b t) :
    NearC 2 (Function.uncurry (time b n)) (s,t) := by
  have hp : 0 < ‖boundaryPoint b t-boundaryPoint b s‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr he.symm)
  filter_upwards [((arc_continuity b).tendsto (s,t)).eventually (Ioi_mem_nhds hp)] with p h
  exact ha _ _ (sub_ne_zero.mp (norm_pos_iff.mp h)).symm

theorem entry_difference (ha : Away b n) (hc : Away b m)
    (he : boundaryPoint b s ≠ boundaryPoint b t) :
    entryRate (difference b n m) s t =
      entryRate (time b n) s t - entryRate (time b m) s t :=
  ((rate_first ((ha.germ he).diff (by decide))).sub
    (rate_first ((hc.germ he).diff (by decide)))).deriv

theorem exit_entry (b : ℝ) (n m : Index) (s t : ℝ) :
    exitRate (difference b n m) s t = entryRate (difference b n m) t s := by
  unfold exitRate entryRate
  congr 1
  funext u
  exact difference_symmetric _ _ _ _ _

#print axioms rate_first
#print axioms rate_last
#print axioms rate_regular
#print axioms rate_joint
#print axioms Away.germ
#print axioms entry_difference
#print axioms exit_entry
end Helmholtz.Simple.Rigidity
end
