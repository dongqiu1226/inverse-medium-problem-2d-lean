import WaHighDisk

/-! Lemma 2.2. Recover first and second directional derivatives directly in
terms of the Fréchet derivatives used in Lemma 2.1. -/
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

def traverse (x y : Node) (t : ℝ) := x+t • y

theorem traverse_zero (x y : Node) : traverse x y 0 = x := by simp [traverse]

theorem traverse_deriv (x y : Node) : HasDerivAt (traverse x y) y 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x)

theorem along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Node → E} (hf : Differentiable ℝ f) (x y : Node) :
    HasDerivAt (fun t ↦ f (traverse x y t)) (fderiv ℝ f x y) 0 := by
  have h := ((hf (traverse x y 0)).hasFDerivAt.comp_hasDerivAt 0 (traverse_deriv x y))
  rwa [traverse_zero] at h

theorem along_second {f : Coef} (hf : ContDiff ℝ ∞ f) (x y : Node) :
    HasDerivAt (fun t ↦ fderiv ℝ f (traverse x y t) y)
      (fderiv ℝ (fderiv ℝ f) x y y) 0 := by
  have hd := (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp)
  simpa using (along hd x y).clm_apply (hasDerivAt_const (0:ℝ) y)

def shiftRadius (x : Node) := inner ℝ x x/2-2

theorem smooth_radius : ContDiff ℝ ∞ shiftRadius := by
  unfold shiftRadius
  exact ((contDiff_id.inner ℝ contDiff_id).div_const _).sub contDiff_const

theorem shift_at (x : Node) : shiftRadius x = ‖x‖^2/2-2 := by
  rw [shiftRadius,real_inner_self_eq_norm_sq]

theorem radius_deriv (x y : Node) :
    HasDerivAt (fun t ↦ shiftRadius (traverse x y t)) (inner ℝ x y) 0 := by
  have h := traverse_deriv x y
  have e := ((h.inner ℝ h).div_const 2).sub_const 2
  rw [traverse_zero,real_inner_comm x y,show (inner ℝ x y + inner ℝ x y)/2 =
    inner ℝ x y by ring] at e
  exact e

theorem linear_deriv (x y : Node) :
    HasDerivAt (fun t ↦ inner ℝ (traverse x y t) y) (‖y‖^2) 0 := by
  simpa only [inner_zero_right,zero_add,real_inner_self_eq_norm_sq] using
    (traverse_deriv x y).inner ℝ (hasDerivAt_const (0:ℝ) y)

#print axioms traverse_zero
#print axioms traverse_deriv
#print axioms along
#print axioms along_second
#print axioms smooth_radius
#print axioms shift_at
#print axioms radius_deriv
#print axioms linear_deriv
end Helmholtz.WaveWindow.Control
end
