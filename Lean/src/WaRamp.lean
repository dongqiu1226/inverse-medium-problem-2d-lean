import WaLine

/-! Lemma 2.2. A smooth convex ramp whose derivative is Mathlib's smooth
transition. It is constant for |x|≤2 and has identity Hessian for |x|≥3. -/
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

def ramp (s : ℝ) := ∫ t in 0..s, Real.smoothTransition t

theorem ramp_deriv (s : ℝ) : HasDerivAt ramp (Real.smoothTransition s) s := by
  have h : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem ramp_smooth : ContDiff ℝ ∞ ramp := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t ↦ (ramp_deriv t).differentiableAt,?_⟩
  rw [show deriv ramp = Real.smoothTransition from funext (fun t ↦ (ramp_deriv t).deriv)]
  exact Real.smoothTransition.contDiff

def wing : Coef := ramp ∘ shiftRadius

theorem wing_smooth : ContDiff ℝ ∞ wing := ramp_smooth.comp smooth_radius

theorem wing_deriv (x y : Node) :
    fderiv ℝ wing x y = Real.smoothTransition (shiftRadius x)*inner ℝ x y := by
  have h := along (wing_smooth.differentiable (by simp)) x y
  have h' := (ramp_deriv (shiftRadius (traverse x y 0))).comp 0 (radius_deriv x y)
  rw [traverse_zero] at h'
  exact h.unique h'

theorem wing_hess (x y : Node) :
    fderiv ℝ (fderiv ℝ wing) x y y =
      deriv Real.smoothTransition (shiftRadius x)*(inner ℝ x y)^2 +
      Real.smoothTransition (shiftRadius x)*‖y‖^2 := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable
      (by simp)
  have h := ((hd (shiftRadius (traverse x y 0))).hasDerivAt.comp 0
    (radius_deriv x y)).mul (linear_deriv x y)
  have h' := along_second wing_smooth x y
  simp only [Function.comp_apply,traverse_zero] at h
  simp only [wing_deriv] at h'
  exact (h'.unique h).trans (by ring)

theorem wing_nonneg (x y : Node) :
    0 ≤ fderiv ℝ (fderiv ℝ wing) x y y := by
  rw [wing_hess]
  exact add_nonneg
    (mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg) (sq_nonneg _))
    (mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _))

#print axioms ramp_deriv
#print axioms ramp_smooth
#print axioms wing_smooth
#print axioms wing_deriv
#print axioms wing_hess
#print axioms wing_nonneg
end Helmholtz.WaveWindow.Control
end
