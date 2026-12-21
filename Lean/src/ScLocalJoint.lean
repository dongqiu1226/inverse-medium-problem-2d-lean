import ScPositiveRows
import CoRowBound

/-!
Lemmas 4.3 and 4.6. Both restrictions are allowed to
be different. The smooth cutoffs have compact spatial support.
Time and both spatial evaluation variables vary together.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap
open Metric


theorem integral_compact_joint {X H : Type*} [MetricSpace X] [ProperSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {K : Set Plane} (hk : IsCompact K) (F : X → Plane → H)
    (hc : Continuous (Function.uncurry F)) (hz : ∀ q, ∀ y ∉ K, F q y = 0) :
    Continuous (fun q ↦ ∫ y, F q y) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  exact integral_compact_at isOpen_univ (mem_univ q) hk F
    (fun _ _ _ ↦ hc.continuousAt) (fun x _ ↦ hz x)

variable {h L R D : ℝ} {κ : SpatialKernel} {f g : Phase → ℝ} {U : Kernel}

def rowWave (h : ℝ) (κ : SpatialKernel) (f g : Phase → ℝ) (U : Kernel) : Kernel :=
  localizedAB h κ (spatialPatch f) (spatialPatch g) U

theorem row_wave_joint (hf : CutRow h κ f L R D) (hg : CutRow h κ g L R D)
    (hu : joint U) : joint (rowWave h κ f g U) := by
  let F := fun q : ℝ × Plane × Plane ↦ fun w : Plane ↦
    left h κ f q.2.1 w * U q.1 w q.2.2
  have h₁ : Continuous (Function.uncurry F) := by
    have hc : Continuous (fun p : (ℝ × Plane × Plane) × Plane ↦
        (p.1.2.1,p.2)) := by fun_prop
    have hc' : Continuous (fun p : (ℝ × Plane × Plane) × Plane ↦
        (p.1.1,p.2,p.1.2.2)) := by fun_prop
    exact (hf.cont.comp hc).mul (hu.comp hc')
  have h₂ := integral_compact_joint (isCompact_closedBall 0 (L+R)) F h₁
    (fun q w hw ↦ by simp [F,hf.input _ _ hw])
  let G := fun q : ℝ × Plane × Plane ↦ fun z : Plane ↦
    conj (left h κ g q.2.2 z) * (∫ w, F (q.1,q.2.1,z) w)
  have h₃ : Continuous (Function.uncurry G) := by
    have hc : Continuous (fun p : (ℝ × Plane × Plane) × Plane ↦
        (p.1.2.2,p.2)) := by fun_prop
    have hc' : Continuous (fun p : (ℝ × Plane × Plane) × Plane ↦
        (p.1.1,p.1.2.1,p.2)) := by fun_prop
    exact (hg.cont.comp hc).star.mul (h₂.comp hc')
  have h₄ := integral_compact_joint (isCompact_closedBall 0 (L+R)) G h₃
    (fun q z hz ↦ by simp [G,hg.input _ _ hz])
  simpa [joint,rowWave,localizedAB,rightTest,leftTest,spatialPatch,F,G] using h₄

#print axioms integral_compact_joint
#print axioms row_wave_joint

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
