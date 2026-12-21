import GeWKBSegment

/-!
Lemma 5.2, lines 1507–1514. Classification A/C.
Verify all hypotheses of differentiation under the integral sign,
using one compact product neighborhood of the radial segment.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo.Ge (NearC axis)

def sectionValue (F : Parametric) (x : Coordinates) (t : ℝ) := F (x,t)

def sectionDerivative (F : Parametric) (x : Coordinates) (t : ℝ) :=
  (fderiv ℝ F (x,t)).comp (ContinuousLinearMap.inl ℝ Coordinates ℝ)

def averaging (F : Parametric) (x : Coordinates) : ℝ :=
  ∫ t in Ioc (0:ℝ) 1, sectionValue F x t

def averagedDerivative (F : Parametric) (x : Coordinates) :=
  ∫ t in Ioc (0:ℝ) 1, sectionDerivative F x t

variable {F : Parametric} {x : Coordinates} {t : ℝ}

theorem derivative_section (h : NearC 1 F (x,t)) :
    HasFDerivAt (fun u ↦ sectionValue F u t) (sectionDerivative F x t) x := by
  have hq : HasFDerivAt (fun u : Coordinates ↦ (u,t))
      (ContinuousLinearMap.inl ℝ Coordinates ℝ) x := by
    have hc : HasFDerivAt (fun _ : Coordinates ↦ t) (0 : Coordinates →L[ℝ] ℝ) x :=
      hasFDerivAt_const _ _
    exact (hasFDerivAt_id x).prodMk hc
  exact (h.diff le_rfl).hasFDerivAt.comp x hq

theorem continuous_section (h : NearC 1 F (x,t)) :
    ContinuousAt (Function.uncurry (sectionDerivative F)) (x,t) := by
  have hg : ContDiffAt ℝ 0 (fderiv ℝ F) (x,t) :=
    h.at_point.fderiv_right (by norm_num)
  have hv := hg.continuousAt
  exact hv.clm_comp continuousAt_const

theorem on_segment (h : ∀ t ∈ closedUnit, NearC 1 F (x,t)) :
    ContinuousOn (sectionValue F x) closedUnit ∧
    ContinuousOn (sectionDerivative F x) closedUnit := by
  have hh (u : ℝ) : ContinuousAt (fun w : ℝ ↦ (x,w)) u := by fun_prop
  exact ⟨fun u hu ↦ ((h u hu).at_point.continuousAt.comp (hh u)).continuousWithinAt,
    fun u hu ↦ ((continuous_section (h u hu)).comp (hh u)).continuousWithinAt⟩

theorem neighborhood_bound (h : ∀ t ∈ closedUnit, NearC 1 F (x,t)) :
    ∃ a M : ℝ, 0 < a ∧ ∀ z ∈ closedBall x a, ∀ u ∈ closedUnit,
      NearC 1 F (z,u) ∧ ‖sectionDerivative F z u‖ ≤ M := by
  obtain ⟨a,ha,hw⟩ := compact_tube h
  have hk : IsCompact (closedBall x a ×ˢ closedUnit) :=
    (isCompact_closedBall x a).prod isCompact_Icc
  have hc : ContinuousOn (Function.uncurry (sectionDerivative F))
      (closedBall x a ×ˢ closedUnit) := by
    rintro ⟨y,u⟩ hy
    exact (continuous_section (hw hy)).continuousWithinAt
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨a,M,ha,fun z hz u hu ↦ ⟨hw ⟨hz,hu⟩,hM (z,u) ⟨hz,hu⟩⟩⟩

#print axioms derivative_section
#print axioms continuous_section
#print axioms on_segment
#print axioms neighborhood_bound
end Helmholtz.Paper.WKB
end
