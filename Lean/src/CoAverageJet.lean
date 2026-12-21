import WaCutFamily
import ScSmoothFamily

/-! Lemma 4.5, lines 772–787. Local use of Lemma 2.2 after signed smoothing.
Differentiate the translated averages also at radius zero. No positivity
of the signed combination is used. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Paper.SmoothFamily
open Helmholtz.Concentration
open Helmholtz.Concentration.Virial (flatOutside)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (NearBall LocalPotential)
open Helmholtz.WaveWindow.Control
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {μ : Measure Plane} [IsProbabilityMeasure μ]
    {n m : Coef} {r D : ℝ}

def shifted {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Plane) (r : ℝ) (f : Plane → F) (x : Plane) :=
  ∫ y, f (x+r • y) ∂μ

set_option maxHeartbeats 1000000 in
theorem shift_int {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ D) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (r : ℝ) (x : Plane) :
    Integrable (fun y ↦ f (x+r • y)) μ := by
  exact (integrable_const D).mono'
    (show Continuous (fun y : Plane => f (x+r • y)) from hf.comp (by fun_prop : Continuous (fun y : Plane => x+r • y))).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ hb _)

theorem shift_derivative (hn : FirstBound n D) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (r : ℝ) (x : Plane) :
    HasFDerivAt (shifted μ r n) (shifted μ r (fderiv ℝ n) x) x := by
  let F := fun x y : Plane ↦ n (x+r • y)
  let F' := fun x y : Plane ↦ fderiv ℝ n (x+r • y)
  have hi (z : Plane) : Integrable (F z) μ :=
    shift_int hn.cd.continuous (fun w ↦ by rw [Real.norm_eq_abs]; exact hn.bound w) μ r z
  have hj : Integrable (F' x) μ :=
    shift_int (hn.cd.continuous_fderiv one_ne_zero) hn.grad μ r x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=F) (F':=F') (bound:=fun _ ↦ D) (s:=univ) univ_mem
    (Eventually.of_forall fun z ↦ (hi z).aestronglyMeasurable)
    (hi x) hj.aestronglyMeasurable
    (Eventually.of_forall fun y z _ ↦ hn.grad _) (integrable_const _) ?_
  refine Eventually.of_forall fun y z _ ↦ ?_
  simpa [F,F',Function.comp_def] using
    ((hn.cd.differentiable one_ne_zero (z+r • y)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜:=ℝ) z).add_const (r • y)))

theorem shift_smooth (hn : FirstBound n D) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (r : ℝ) : ContDiff ℝ 1 (shifted μ r n) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (shift_derivative hn μ r x).differentiableAt,?_⟩
  have he : fderiv ℝ (shifted μ r n) = shifted μ r (fderiv ℝ n) :=
    funext fun x ↦ (shift_derivative hn μ r x).fderiv
  rw [he]
  have hc := hn.cd.continuous_fderiv one_ne_zero
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_of_dominated (bound:=fun _ ↦ D)
  · exact Eventually.of_forall fun z ↦ (shift_int hc hn.grad μ r z).aestronglyMeasurable
  · exact Eventually.of_forall fun z ↦ Eventually.of_forall fun y ↦ hn.grad _
  · exact integrable_const _
  · exact Eventually.of_forall fun y ↦ (hc.comp (continuous_id.add continuous_const)).continuousAt

#print axioms shift_int
#print axioms shift_derivative
#print axioms shift_smooth
end Helmholtz.Paper.SmoothFamily
end
