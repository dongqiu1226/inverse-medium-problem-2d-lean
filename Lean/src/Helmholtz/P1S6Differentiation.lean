import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Helmholtz.P1S6MixedTime

/-! Lemma 6.3, lines 2540–2559. Class C. Differentiate the finite-time primitive on the full phase space. -/
noncomputable section
open scoped ContDiff Topology Interval
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : ℝ → E → F} {T : ℝ}

def timeIntegral (T : ℝ) (u : ℝ → E → F) (x : E) :=
  ∫ t in (0:ℝ)..T, u t x

theorem time_differential (hu : ContDiff ℝ ∞ (Function.uncurry u)) (x : E) (T : ℝ) :
    HasFDerivAt (timeIntegral T u) (timeIntegral T (fun s => fderiv ℝ (u s)) x) x := by
  let := FiniteDimensional.proper ℝ E
  let S := Metric.closedBall x 1
  have hs : S ∈ 𝓝 x := Metric.closedBall_mem_nhds x zero_lt_one
  have hsc : IsCompact S := isCompact_closedBall x 1
  have hd := (space_smooth hu).continuous
  obtain ⟨C,hC⟩ := (isCompact_uIcc.prod hsc).exists_bound_of_continuousOn
    (hd.continuousOn (s:=uIcc (0:ℝ) T ×ˢ S))
  have hc (y : E) : Continuous fun t => u t y :=
    hu.continuous.comp (continuous_id.prodMk continuous_const)
  have hv : Continuous fun t => fderiv ℝ (u t) x :=
    hd.comp (continuous_id.prodMk continuous_const)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F:=fun y t => u t y) (F':=fun y t => fderiv ℝ (u t) y)
    (μ:=volume) (a:=0) (b:=T) (bound:=fun _ => C) hs
    (Eventually.of_forall (fun y => (hc y).aestronglyMeasurable))
    ((hc x).intervalIntegrable _ _) hv.aestronglyMeasurable ?_
    intervalIntegrable_const ?_
  · rw [ae_restrict_iff' measurableSet_uIoc]
    exact Eventually.of_forall fun t ht y hy => hC (t,y) ⟨uIoc_subset_uIcc ht,hy⟩
  · refine Eventually.of_forall fun t y _ => ?_
    have hz : ContDiff ℝ ∞ (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
    exact ((contDiff_infty_iff_fderiv.mp hz).1 y).hasFDerivAt

#print axioms timeIntegral
#print axioms time_differential
end Helmholtz.Instability.P1Flow

