import WaRamp

/-! Lemma 2.2. The added convex potential has zero first and second jets on
the entire contrast disk. It is exactly quadratic outside a larger disk. -/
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

variable {x : Node} {m : Coef}

theorem inner_transition (hx : ‖x‖ ≤ 3/2) :
    Real.smoothTransition (shiftRadius x) = 0 ∧
    deriv Real.smoothTransition (shiftRadius x) = 0 := by
  have ht : shiftRadius x < 0 := by rw [shift_at]; nlinarith [norm_nonneg x]
  have h : Real.smoothTransition =ᶠ[𝓝 (shiftRadius x)] fun _ ↦ 0 := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  exact ⟨h.self_of_nhds,by rw [h.deriv_eq]; simp⟩

theorem outer_transition (hx : 3 ≤ ‖x‖) :
    Real.smoothTransition (shiftRadius x) = 1 ∧
    deriv Real.smoothTransition (shiftRadius x) = 0 := by
  have ht : 1 < shiftRadius x := by rw [shift_at]; nlinarith
  have h : Real.smoothTransition =ᶠ[𝓝 (shiftRadius x)] fun _ ↦ 1 := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
  exact ⟨h.self_of_nhds,by rw [h.deriv_eq]; simp⟩

theorem inner_wing (m : Coef) (hx : ‖x‖ ≤ 3/2) (y : Node) :
    metricHessian m wing x y = 0 := by
  obtain ⟨h,h'⟩ := inner_transition hx
  unfold metricHessian
  rw [wing_deriv,wing_deriv,wing_hess,h,h']
  ring

theorem flat_derivative (hm : flatOutside m (3/2)) (hx : 3/2 < ‖x‖) :
    fderiv ℝ m x = 0 := by
  have h : m =ᶠ[𝓝 x] fun _ ↦ (1:ℝ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hm y hy
  rw [h.fderiv_eq]
  simp

theorem flat_hessian (hm : flatOutside m (3/2)) (hx : 3/2 < ‖x‖)
    (f : Coef) (y : Node) : metricHessian m f x y = fderiv ℝ (fderiv ℝ f) x y y := by
  have hd := flat_derivative hm hx
  have hz : force m x = 0 := by
    have he := force_inner m x (force m x)
    rw [hd,ContinuousLinearMap.zero_apply,mul_zero,real_inner_self_eq_norm_sq] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  simp [metricHessian,hd,hz]

theorem wing_positive (hm : flatOutside m (3/2)) (x y : Node) :
    0 ≤ metricHessian m wing x y := by
  rcases le_or_gt ‖x‖ (3/2) with hi | ho
  · rw [inner_wing m hi]
  rw [flat_hessian hm ho]
  exact wing_nonneg x y

theorem wing_outer (hx : 3 ≤ ‖x‖) (y : Node) :
    fderiv ℝ wing x y = inner ℝ x y ∧
      fderiv ℝ (fderiv ℝ wing) x y y = ‖y‖^2 := by
  obtain ⟨h,h'⟩ := outer_transition hx
  rw [wing_deriv,wing_hess,h,h']
  simp

#print axioms inner_transition
#print axioms outer_transition
#print axioms inner_wing
#print axioms flat_derivative
#print axioms flat_hessian
#print axioms wing_positive
#print axioms wing_outer
end Helmholtz.WaveWindow.Control
end
