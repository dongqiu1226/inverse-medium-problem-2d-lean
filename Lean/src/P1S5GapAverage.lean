import P1S5CylinderTime

/-!
Class C. Lemma 5.5, source/main.tex 1678–1682.
Integrate also with respect to a parameter along a gap secant.
This version permits any finite-dimensional domain of parameters.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1400000

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {F : X × ℝ → ℝ}

def partialAv (T : ℝ) (F : X × ℝ → ℝ) (z : X) :=
  ∫ t in Icc 0 T, F (z,t)

def partialFirst (F : X × ℝ → ℝ) (p : X × ℝ) :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X ℝ)

omit [FiniteDimensional ℝ X] in
theorem first_cont (h : ContDiff ℝ 1 F) : Continuous (partialFirst F) :=
  (h.continuous_fderiv (by norm_num)).clm_comp continuous_const

theorem partial_derivative (h : ContDiff ℝ 1 F) (T : ℝ) (z : X) :
    HasFDerivAt (partialAv T F) (∫ t in Icc 0 T, partialFirst F (z,t)) z := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc (a:=0) (b:=T))).exists_bound_of_continuousOn (first_cont h).continuousOn
  have hi (y : X) : IntegrableOn (fun t => F (y,t)) (Icc 0 T) :=
    (h.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun y t => F (y,t)) (F':=fun y t => partialFirst F (y,t))
    (bound:=fun _ => C) (closedBall_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun y => (hi y).aestronglyMeasurable) (hi z)
    ((first_cont h).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ?_ (integrableOn_const measure_Icc_lt_top.ne) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y hy
    exact hC (y,t) ⟨hy,ht⟩
  exact Eventually.of_forall fun t y _ =>
    (h.differentiable (by norm_num) (y,t)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t)

theorem partial_regular (h : ContDiff ℝ 1 F) (T : ℝ) : ContDiff ℝ 1 (partialAv T F) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (partial_derivative h T z).differentiableAt,?_⟩
  have he : fderiv ℝ (partialAv T F) = fun z => ∫ t in Icc 0 T, partialFirst F (z,t) :=
    funext fun z => (partial_derivative h T z).fderiv
  rw [he,continuous_iff_continuousAt]
  intro z
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc (a:=0) (b:=T))).exists_bound_of_continuousOn (first_cont h).continuousOn
  apply continuousAt_of_dominated (bound:=fun _ => C)
  · exact Eventually.of_forall fun y =>
      ((first_cont h).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds z zero_lt_one] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hC (y,t) ⟨hy,ht⟩
  · exact integrableOn_const measure_Icc_lt_top.ne
  exact Eventually.of_forall fun t =>
    ((first_cont h).comp (continuous_id.prodMk continuous_const)).continuousAt


#print axioms first_cont
#print axioms partial_derivative
#print axioms partial_regular
end Helmholtz.Interfaces.RayForms
end
