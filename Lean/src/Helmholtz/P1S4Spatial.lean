import Helmholtz.P1S4ScreenFreq
import Helmholtz.P1S4Variation

/-! Lemmas 4.2 and 4.4, C. Smooth h-dependent spatial
localization and exact recovery of the unlocalized ball tests
when the two test balls are contained in the plateaus. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mean
open Helmholtz.P1S4Resolvent
open scoped InnerProduct ContDiff
namespace Helmholtz.P1S4Local

def bump {R : ℝ} (hr : 0 < R) (x : Plane) : ContDiffBump x :=
  ⟨R,2*R,hr,by linarith⟩

def cutoff (x : Plane) (R : ℝ) : Plane → ℝ :=
  if hr : 0 < R then (bump hr x : Plane → ℝ) else 0

def truncate (x : Plane) (R : ℝ) := multiplierOp (cutoff x R)

def localOp (A : Op) (x y : Plane) (R : ℝ) : Op :=
  truncate x R * A * truncate y R

variable {R r : ℝ}

theorem cutoff_mult (hr : 0 < R) (x : Plane) : Multiplier (cutoff x R) (truncate x R) := by
  rw [truncate,cutoff,dif_pos hr]
  exact multiply ((bump hr x).contDiff (n:=1)).continuous (bump hr x).hasCompactSupport

theorem cutoff_one (hr : 0 < R) {x z : Plane} (hz : dist z x ≤ R) : cutoff x R z = 1 := by
  rw [cutoff,dif_pos hr]
  exact (bump hr x).one_of_mem_closedBall (mem_closedBall.mpr hz)

theorem cutoff_zero (hr : 0 < R) {x z : Plane} (hz : 2*R ≤ dist z x) :
    cutoff x R z = 0 := by
  rw [cutoff,dif_pos hr]
  exact (bump hr x).zero_of_le_dist hz

theorem truncate_test (hr : 0 < R) (hs : r ≤ R) (x : Plane) :
    truncate x R (test x r) = test x r := by
  apply Lp.ext
  filter_upwards [cutoff_mult hr x (test x r),P1S4Mean.value x r] with z hz hv
  rw [hz,hv]
  by_cases hu : z ∈ closedBall x r
  · rw [cutoff_one hr ((mem_closedBall.mp hu).trans hs),Complex.ofReal_one,one_mul]
  rw [indicator_of_notMem hu,mul_zero]

theorem truncate_pair (hr : 0 < R) (hs : r ≤ R) (x y : Plane) (A : Op) :
    pair (localOp A x y R) x y r = pair A x y r := by
  change inner ℂ (test x r) (truncate x R (A (truncate y R (test y r)))) = _
  rw [truncate_test hr hs,← (cutoff_mult hr x).inner,truncate_test hr hs]
  rfl

theorem local_point {A : Op} {W : Pair → ℂ} {x y : Plane} {D : ℝ}
    (hc : Continuous W) (hW : Represents A W) (hr : 0 < r) (hs : r ≤ R)
    (hv : ∀ u ∈ closedBall x r, ∀ v ∈ closedBall y r, ‖W (x,y) - W (u,v)‖ ≤ D) :
    ‖W (x,y)‖ ≤ D + ‖localOp A x y R‖ / P1S4Mean.area r := by
  have h := hr.trans_le hs
  have hp := area_pos hr
  refine point hc hW hr hv ?_
  rw [← truncate_pair h hs]
  exact (pair_bound _ _ _ hr).trans_eq (by field_simp)

#print axioms cutoff_mult
#print axioms cutoff_one
#print axioms cutoff_zero
#print axioms truncate_test
#print axioms truncate_pair
#print axioms local_point
end Helmholtz.P1S4Local
end
