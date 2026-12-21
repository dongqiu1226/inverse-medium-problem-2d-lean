import NextB2Primitive

/-! The parameter version of P1S5CylinderTime, keeping the extra
metric parameter through differentiation and integration. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 2800000
variable {F : Point × ℝ → ℝ}

def jointRow (T : ℝ) (F : Point × ℝ → ℝ) (z : Point) :=
  ∫ t in Icc 0 T, F (z,t)

def jointDeriv (F : Point × ℝ → ℝ) (p : Point × ℝ) :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ Point ℝ)

theorem joint_cont (h : ContDiff ℝ 1 F) : Continuous (jointDeriv F) :=
  (h.continuous_fderiv (by norm_num)).clm_comp continuous_const

theorem joint_derivative (h : ContDiff ℝ 1 F) (T : ℝ) (z : Point) :
    HasFDerivAt (jointRow T F) (∫ t in Icc 0 T, jointDeriv F (z,t)) z := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc (a:=0) (b:=T))).exists_bound_of_continuousOn (joint_cont h).continuousOn
  have hi (y : Point) : IntegrableOn (fun t => F (y,t)) (Icc 0 T) :=
    (h.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun y t => F (y,t)) (F':=fun y t => jointDeriv F (y,t))
    (bound:=fun _ => C) (closedBall_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun y => (hi y).aestronglyMeasurable) (hi z)
    ((joint_cont h).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ?_ (integrableOn_const measure_Icc_lt_top.ne) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y hy
    exact hC (y,t) ⟨hy,ht⟩
  exact Eventually.of_forall fun t y _ =>
    (h.differentiable (by norm_num) (y,t)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜:=ℝ) y t)

theorem joint_regular (h : ContDiff ℝ 1 F) (T : ℝ) : ContDiff ℝ 1 (jointRow T F) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (joint_derivative h T z).differentiableAt,?_⟩
  have he : fderiv ℝ (jointRow T F) = fun z => ∫ t in Icc 0 T, jointDeriv F (z,t) :=
    funext fun z => (joint_derivative h T z).fderiv
  rw [he,continuous_iff_continuousAt]
  intro z
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc (a:=0) (b:=T))).exists_bound_of_continuousOn (joint_cont h).continuousOn
  apply continuousAt_of_dominated (bound:=fun _ => C)
  · exact Eventually.of_forall fun y =>
      ((joint_cont h).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds z zero_lt_one] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hC (y,t) ⟨hy,ht⟩
  · exact integrableOn_const measure_Icc_lt_top.ne
  exact Eventually.of_forall fun t =>
    ((joint_cont h).comp (continuous_id.prodMk continuous_const)).continuousAt

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
