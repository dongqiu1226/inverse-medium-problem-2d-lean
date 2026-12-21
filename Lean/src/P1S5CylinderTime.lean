import P1S5EndpointRows

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Differentiate a C¹ endpoint family on a fixed compact time interval.
The derivative is bounded on compact parameter neighborhoods.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
variable {b T : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes}
  {f g : Plane → ℝ} {v : Contrast} {E : EndpointChange b} {F : ArcPair × ℝ → ℝ}

def timeRow (T : ℝ) (F : ArcPair × ℝ → ℝ) (z : ArcPair) :=
  ∫ t in Icc 0 T, F (z,t)

def endDeriv (F : ArcPair × ℝ → ℝ) (p : ArcPair × ℝ) :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ ArcPair ℝ)

theorem end_cont (h : ContDiff ℝ 1 F) : Continuous (endDeriv F) :=
  (h.continuous_fderiv (by norm_num)).clm_comp continuous_const

theorem time_derivative (h : ContDiff ℝ 1 F) (T : ℝ) (z : ArcPair) :
    HasFDerivAt (timeRow T F) (∫ t in Icc 0 T, endDeriv F (z,t)) z := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc (a:=0) (b:=T))).exists_bound_of_continuousOn (end_cont h).continuousOn
  have hi (y : ArcPair) : IntegrableOn (fun t => F (y,t)) (Icc 0 T) :=
    (h.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun y t => F (y,t)) (F':=fun y t => endDeriv F (y,t))
    (bound:=fun _ => C) (closedBall_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun y => (hi y).aestronglyMeasurable) (hi z)
    ((end_cont h).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ?_ (integrableOn_const measure_Icc_lt_top.ne) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y hy
    exact hC (y,t) ⟨hy,ht⟩
  exact Eventually.of_forall fun t y _ =>
    (h.differentiable (by norm_num) (y,t)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t)

theorem time_regular (h : ContDiff ℝ 1 F) (T : ℝ) : ContDiff ℝ 1 (timeRow T F) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (time_derivative h T z).differentiableAt,?_⟩
  have he : fderiv ℝ (timeRow T F) = fun z => ∫ t in Icc 0 T, endDeriv F (z,t) :=
    funext fun z => (time_derivative h T z).fderiv
  rw [he,continuous_iff_continuousAt]
  intro z
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc (a:=0) (b:=T))).exists_bound_of_continuousOn (end_cont h).continuousOn
  apply continuousAt_of_dominated (bound:=fun _ => C)
  · exact Eventually.of_forall fun y =>
      ((end_cont h).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds z zero_lt_one] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hC (y,t) ⟨hy,ht⟩
  · exact integrableOn_const measure_Icc_lt_top.ne
  exact Eventually.of_forall fun t =>
    ((end_cont h).comp (continuous_id.prodMk continuous_const)).continuousAt

def dArc {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : ArcPair × ℝ → X) (p : ArcPair × ℝ) :=
  fderiv ℝ F p (((1,0) : ArcPair),0)

theorem time_slope (h : ContDiff ℝ 1 F) (T : ℝ) (z : ArcPair) :
    ds (timeRow T F) z = ∫ t in Icc 0 T, dArc F (z,t) := by
  have hi : IntegrableOn (fun t => endDeriv F (z,t)) (Icc 0 T) :=
    ((end_cont h).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  rw [ds,(time_derivative h T z).fderiv,ContinuousLinearMap.integral_apply hi]
  rfl

#print axioms end_cont
#print axioms time_derivative
#print axioms time_regular
#print axioms time_slope
end Helmholtz.Interfaces.RayForms
end
