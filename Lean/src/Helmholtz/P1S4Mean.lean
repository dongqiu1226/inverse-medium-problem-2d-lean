import Helmholtz.Interfaces

/-! Lemma 4.2, C. Test the true continuous kernel on two small
balls. In dimension two the operator norm loses just the reciprocal
of a single area. This gives an alternative to graph-norm
regularization for phase-space cutoffs. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.P1S4Mean

def unitArea : ℝ := volume.real (closedBall (0:Plane) 1)
def area (r : ℝ) := r^2*unitArea

def test (x : Plane) (r : ℝ) : State :=
  indicatorConstLp 2 measurableSet_closedBall (isCompact_closedBall x r).measure_lt_top.ne 1

def pair (A : Op) (x y : Plane) (r : ℝ) := inner ℂ (test x r) (A (test y r))

theorem unit_pos : 0 < unitArea :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

theorem area_pos {r : ℝ} (hr : 0 < r) : 0 < area r :=
  mul_pos (sq_pos_of_pos hr) unit_pos

theorem volume_eq (x : Plane) {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall x r) = area r := by
  rw [Measure.addHaar_real_closedBall' volume x hr.le,finrank_euclideanSpace_fin]
  rfl

theorem value (x : Plane) (r : ℝ) :
    ⇑(test x r) =ᵐ[volume] (closedBall x r).indicator (fun _ => (1:ℂ)) :=
  indicatorConstLp_coeFn

theorem bounded (x : Plane) (r : ℝ) :
    ∃ R : ℝ, ∀ᵐ y : Plane ∂volume, R ≤ ‖y‖ → test x r y = 0 := by
  refine ⟨‖x‖+r+1,?_⟩
  filter_upwards [value x r] with y hy hy'
  have he : y ∉ closedBall x r := by
    intro h
    rw [mem_closedBall] at h
    have h' := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_right] at h'
    linarith
  rw [hy,indicator_of_notMem he]

theorem norm_test (x : Plane) {r : ℝ} (hr : 0 < r) :
    ‖test x r‖ = Real.sqrt (area r) := by
  rw [test,norm_indicatorConstLp (by norm_num) (by simp),norm_one,one_mul,
    volume_eq x hr,Real.sqrt_eq_rpow]
  simp

theorem pair_eq (A : Op) (x y : Plane) (r : ℝ) :
    pair A x y r = ∫ z in closedBall x r, A (test y r) z := by
  unfold pair
  exact L2.inner_indicatorConstLp_one _ _ _

theorem pair_bound (A : Op) (x y : Plane) {r : ℝ} (hr : 0 < r) :
    ‖pair A x y r‖ ≤ ‖A‖ * area r := by
  unfold pair
  refine (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)).trans_eq ?_)
  rw [norm_test x hr,norm_test y hr,mul_left_comm,← sq,Real.sq_sqrt (area_pos hr).le]

theorem ball_integral {A : Op} {W : Pair → ℂ} (hW : Represents A W) (y : Plane) (r : ℝ) :
    ∀ᵐ u ∂volume, A (test y r) u = ∫ v in closedBall y r, W (u,v) := by
  filter_upwards [hW (test y r) (bounded y r)] with u hu
  rw [hu.2,← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [value y r] with v hv
  by_cases h : v ∈ closedBall y r <;> simp [h,hv]

#print axioms unit_pos
#print axioms area_pos
#print axioms volume_eq
#print axioms value
#print axioms bounded
#print axioms norm_test
#print axioms pair_eq
#print axioms pair_bound
#print axioms ball_integral
end Helmholtz.P1S4Mean
end
