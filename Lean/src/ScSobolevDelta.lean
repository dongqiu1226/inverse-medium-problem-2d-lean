import ScInteractionDelta

/-!
Lemma 4.7, lines 1126–1135. H^{5/2} branch. The
argument telescopes through the original first field and
the smooth second field, avoiding any separate bound on
a product of two differences.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


/-- Inputs are cut resolvent and field conditions of 2.2, row control
of 4.5 and the quantitative smoothing estimate from line 785.
The 4.7 tested product is not one of the conditions. -/
structure SobolevInput (h k L A C Q : ℝ) (r s : RowFamily) : Prop where
  original : rowControl (diskRow L r) C
  smooth : rowControl (diskRow L s) C
  data : ∃ (n m : Medium) (u v : Total) (d : ℝ) (R : Resolvent) (q : Signal),
    cutResolvent R n k d L ∧ ‖R‖ ≤ A/k ∧
    totalSolution n k u ∧ totalSolution m k v ∧
    (∀ x, ‖x‖ ≤ L → anglesOf v s x) ∧
    (∀ x, ‖x‖ ≤ L → anglesOf u r x) ∧
    (∀ᵐ x : Plane, q x = ((m x - n x:ℝ):ℂ)) ∧
    ‖q‖ ≤ Q*(radius h)^(5/2:ℝ) ∧
    (∀ x, L < ‖x‖ → m x = n x) ∧
    (∀ g, tsupport (sourceWave n m v g) ⊆ Metric.closedBall (0:Plane) d) ∧
    ∀ g, ∃ F : Signal, ∀ᵐ x : Plane, F x = sourceWave n m v g x

variable {h k L A B C Q S : ℝ} {e : ℕ → CircleL2}
variable {r s w t : RowFamily} {v : Signal}

theorem sobolev_one (he : circleBasis e)
    (hh : 0 < h) (hu : h ≤ 1) (hk : 0 < k) (hb : h*k ≤ B)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hq : 0 ≤ Q)
    (hr : SobolevInput h k L A C Q r s)
    (ht : rowControl t C) (hcol : ColumnBound t (C*h^(1/2:ℝ)))
    (hv : budget83 v S) (rev : Bool) :
    ‖orderedInteraction rev (diskRow L s - diskRow L r) t v‖ ≤
      sobolevCost A B C Q*h^(3/2:ℝ)*S := by
  obtain ⟨n,m,u,w,d,R,q,hR,hn,ho,hs,hw,hu',hq',hsize,heq,hsup,hf⟩ := hr.data
  have hd := row_sub hr.smooth.1 hr.original.1
  have ht' := physical_transfer hk hR hn ho hs hw hu' hd hq' heq hsup hf
  exact sobolev_replacement he hh hu hk hb ha hc hq hr.smooth.1.1
    (Eventually.of_forall hr.smooth.2) ht.1.1 (Eventually.of_forall ht.2)
    hcol hv hd ht' hsize rev

theorem sobolev_both (he : circleBasis e) (hh : 0 < h) (hu : h ≤ 1)
    (hk : 0 < k) (hb : h*k ≤ B)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hq : 0 ≤ Q)
    (hr : SobolevInput h k L A C Q r s) (hw : SobolevInput h k L A C Q w t)
    (hcol : ColumnBound (diskRow L r) (C*h^(1/2:ℝ)))
    (hcol' : ColumnBound (diskRow L t) (C*h^(1/2:ℝ)))
    (hd : onDisk L v) (hv : budget83 v S) :
    ‖interaction s t v - interaction r w v‖ ≤
      2*sobolevCost A B C Q*h^(3/2:ℝ)*S := by
  rw [disk_interaction hd s t,disk_interaction hd r w,
    interaction_change hr.smooth hr.original hw.smooth.1 hw.original.1]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add
    (sobolev_one he hh hu hk hb ha hc hq hr hw.smooth hcol' hv false)
    (sobolev_one he hh hu hk hb ha hc hq hw hr.original hcol hv true)).trans_eq ?_
  ring

#print axioms sobolev_one
#print axioms sobolev_both

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
