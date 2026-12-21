import WaFlat

/-! Lemma 2.2. Patch a compact potential by adding a large multiple of the
convex radial ramp. On its original disk the metric Hessian only increases. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)

def reinforce (f : Coef) (L : ℝ) : Coef := fun x ↦ f x + L*wing x

variable {f m : Coef} {L : ℝ}

theorem reinforce_smooth (hf : ContDiff ℝ ∞ f) (L : ℝ) :
    ContDiff ℝ ∞ (reinforce f L) :=
  hf.add (contDiff_const.mul wing_smooth)

theorem reinforce_deriv (hf : ContDiff ℝ ∞ f) (L : ℝ) (x y : Node) :
    fderiv ℝ (reinforce f L) x y = fderiv ℝ f x y + L*fderiv ℝ wing x y := by
  have h := along ((reinforce_smooth hf L).differentiable (by simp)) x y
  exact h.unique ((along (hf.differentiable (by simp)) x y).add
    ((along (wing_smooth.differentiable (by simp)) x y).const_mul L))

theorem reinforce_hess (hf : ContDiff ℝ ∞ f) (L : ℝ) (x y : Node) :
    fderiv ℝ (fderiv ℝ (reinforce f L)) x y y =
      fderiv ℝ (fderiv ℝ f) x y y + L*fderiv ℝ (fderiv ℝ wing) x y y := by
  have h := along_second (reinforce_smooth hf L) x y
  simp only [reinforce_deriv hf] at h
  exact h.unique ((along_second hf x y).add ((along_second wing_smooth x y).const_mul L))

theorem reinforce_metric (hf : ContDiff ℝ ∞ f) (m : Coef) (L : ℝ) (x y : Node) :
    metricHessian m (reinforce f L) x y =
      metricHessian m f x y + L*metricHessian m wing x y := by
  unfold metricHessian
  rw [reinforce_hess hf,reinforce_deriv hf,reinforce_deriv hf]
  ring

theorem reinforce_inner (hf : ContDiff ℝ ∞ f) (hm : flatOutside m (3/2))
    {c : ℝ} (hv : ConvexBall m f 3 c) (hL : 0 ≤ L) :
    ConvexBall m (reinforce f L) 3 c := by
  intro x hx y
  rw [reinforce_metric hf]
  exact (hv x hx y).trans (le_add_of_nonneg_right (mul_nonneg hL (wing_positive hm x y)))

theorem reinforce_outer (hf : ContDiff ℝ ∞ f) (hm : flatOutside m (3/2))
    {x : Node} (hx : 3 ≤ ‖x‖) (L : ℝ) (y : Node) :
    metricHessian m (reinforce f L) x y =
      fderiv ℝ (fderiv ℝ f) x y y + L*‖y‖^2 := by
  rw [flat_hessian hm (by linarith : 3/2 < ‖x‖),reinforce_hess hf,(wing_outer hx y).2]

#print axioms reinforce_smooth
#print axioms reinforce_deriv
#print axioms reinforce_hess
#print axioms reinforce_metric
#print axioms reinforce_inner
#print axioms reinforce_outer
end Helmholtz.WaveWindow.Control
end
