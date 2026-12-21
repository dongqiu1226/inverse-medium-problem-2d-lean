import GeWKBIntegrand

/-!
Lemma 5.2, lines 1507–1514. Classification A/C.
Continuous dependence of the Fréchet derivative of the integral
on both the upper endpoint and the angle.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo.Ge (NearC axis)

variable {F : Parametric} {x : Coordinates}

theorem differentiate_average (h : ∀ t ∈ closedUnit, NearC 1 F (x,t)) :
    HasFDerivAt (averaging F) (averagedDerivative F x) x ∧
      ContinuousAt (averagedDerivative F) x := by
  obtain ⟨a,M,ha,hw⟩ := neighborhood_bound h
  have hs := closedBall_mem_nhds x ha
  have ht (u : Coordinates) (hu : u ∈ closedBall x a) :
      ∀ t ∈ closedUnit, NearC 1 F (u,t) := fun t h₁ ↦ (hw u hu t h₁).1
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hF : ∀ᶠ u in 𝓝 x, AEStronglyMeasurable (sectionValue F u) μ := by
    filter_upwards [hs] with u hu
    exact (((on_segment (ht u hu)).1).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hd (u : Coordinates) (hu : u ∈ closedBall x a) :
      AEStronglyMeasurable (sectionDerivative F u) μ :=
    (((on_segment (ht u hu)).2).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hi : Integrable (sectionValue F x) μ :=
    ((on_segment h).1.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hM : Integrable (fun _ : ℝ ↦ M) μ :=
    integrableOn_const (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤)
  have hb : ∀ᵐ t ∂μ, ∀ u ∈ closedBall x a, ‖sectionDerivative F u t‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact fun u hu ↦ (hw u hu t (Ioc_subset_Icc_self ht')).2
  constructor
  · refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := sectionValue F) (F' := sectionDerivative F) (μ := μ)
      hs hF hi (hd x (mem_closedBall_self ha.le)) hb hM ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact fun u hu ↦ derivative_section (ht u hu t (Ioc_subset_Icc_self ht'))
  · unfold ContinuousAt averagedDerivative
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Filter.Eventually.mono hs hd) ?_ hM ?_
    · filter_upwards [hs] with u hu
      exact hb.mono fun t hh ↦ hh u hu
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
      exact ((continuous_section (h t (Ioc_subset_Icc_self ht'))).comp (f := fun y : Coordinates ↦ (y,t))
        (show ContinuousAt (fun y : Coordinates ↦ (y,t)) x by fun_prop)).tendsto

theorem smooth_average (h : ∀ t ∈ closedUnit, NearC 1 F (x,t)) :
    NearC 1 (averaging F) x := by
  obtain ⟨a,ha,hu⟩ := compact_tube h
  let u := ball x a
  have ho : IsOpen u := isOpen_ball
  have h₀ (z : Coordinates) (hz : z ∈ u) : ∀ t ∈ closedUnit, NearC 1 F (z,t) :=
    fun t ht ↦ hu ⟨ball_subset_closedBall hz,ht⟩
  have hd : DifferentiableOn ℝ (averaging F) u := fun z hz ↦
    (differentiate_average (h₀ z hz)).1.differentiableAt.differentiableWithinAt
  have he : ContinuousOn (averagedDerivative F) u := fun z hz ↦
    (differentiate_average (h₀ z hz)).2.continuousWithinAt
  have hq : ContinuousOn (fderiv ℝ (averaging F)) u :=
    he.congr (fun z hz ↦ (differentiate_average (h₀ z hz)).1.fderiv)
  have hc : ContDiffOn ℝ (0+1) (averaging F) u := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen ho, contDiffOn_zero]
    exact ⟨hd, by simp, hq⟩
  apply NearC.from_open _ ho (mem_ball_self ha)
  simpa using hc

#print axioms differentiate_average
#print axioms smooth_average
end Helmholtz.Paper.WKB
end
