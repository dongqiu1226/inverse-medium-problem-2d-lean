import WaCollar

/-! Lemma 2.2. Choose a strictly positive radial compensation, with a
uniform lower bound depending only on the original convexity certificate. -/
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

variable {b c L : ℝ} {x : Node} {f m : Coef}

theorem floor_inner (hx : ‖x‖ ≤ b) (c L : ℝ) : floorField b c L x = c := by
  have h : shiftRadius x - (b^2/2-2) ≤ 0 := by
    rw [shift_at]
    nlinarith [norm_nonneg x]
  unfold floorField
  rw [Real.smoothTransition.zero_of_nonpos h,mul_zero,add_zero]

theorem floor_outer (hb : 3 < b) (hx : ‖x‖ = b+1) (c L : ℝ) :
    floorField b c L x = L := by
  have h : 1 ≤ shiftRadius x - (b^2/2-2) := by
    rw [shift_at,hx]
    linarith
  unfold floorField
  rw [Real.smoothTransition.one_of_one_le h]
  ring

theorem bounded_hessian (hf : ContDiff ℝ ∞ f) (b : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x : Node, ‖x‖ ≤ b → ∀ y : Node,
      -(H*‖y‖^2) ≤ fderiv ℝ (fderiv ℝ f) x y y := by
  have h := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hf).2).2
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Node) b).exists_bound_of_continuousOn
    h.continuous.continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro x hx y
  have h₁ := (hM x (by simpa [Metric.mem_closedBall] using hx)).trans (le_max_left M 0)
  let d := fderiv ℝ (fderiv ℝ f) x
  have h₂ : ‖d y‖ ≤ max M 0 * ‖y‖ :=
    (d.le_opNorm y).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg y))
  have h₃ := (d y).le_opNorm y
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg y))
  rw [Real.norm_eq_abs] at h₄
  change -(max M 0*‖y‖^2) ≤ d y y
  linarith [neg_le_abs (d y y)]

theorem global_floor (hf : ContDiff ℝ ∞ f) (hm : flatOutside m (3/2))
    (hb : 3 < b) (hzero : EventuallyZero f b) (hc : 0 < c) (hv : ConvexBall m f 3 c)
    {H : ℝ} (hH : 0 ≤ H)
    (hh : ∀ x : Node, ‖x‖ ≤ b → ∀ y : Node,
      -(H*‖y‖^2) ≤ fderiv ℝ (fderiv ℝ f) x y y) :
    CurvatureFloor m (reinforce f (c+H)) (floorField b c (c+H)) (b+1) := by
  intro x _ y
  rcases le_or_gt ‖x‖ 3 with hx | hx
  · rw [floor_inner (hx.trans hb.le)]
    exact reinforce_inner hf hm hv (by positivity) x hx y
  rw [reinforce_outer hf hm hx.le,hm x (by linarith),one_mul]
  rcases le_or_gt ‖x‖ b with ht | ht
  · rw [floor_inner ht]
    linarith [hh x ht y]
  · rw [(vanish_jet hzero ht).2,ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply,
      zero_add]
    exact mul_le_mul_of_nonneg_right (floor_bounds (by linarith : c ≤ c+H) b x).2
      (sq_nonneg _)

#print axioms floor_inner
#print axioms floor_outer
#print axioms bounded_hessian
#print axioms global_floor
end Helmholtz.WaveWindow.Control
end
