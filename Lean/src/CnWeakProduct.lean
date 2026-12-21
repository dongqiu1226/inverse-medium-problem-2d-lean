import CnWindowResolvent

/-!
Lemma 3.2, line 636. Product rule with precisely the spatial Hessian and
coordinate vectors of the local resolvent. Derivatives here act on smooth
test functions and cutoffs only.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent


open Helmholtz.Concentration (basisVec)

def dx (i : Fin 2) (f : Field) : Field :=
  fun x ↦ fderiv ℝ f x (basisVec i)

variable {φ ψ : Field}

theorem dx_smooth (i : Fin 2) (h : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (dx i φ) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem dx_apply (i : Fin 2) (h : ContDiff ℝ ∞ φ) (x : Plane) :
    dx i (dx i φ) x = fderiv ℝ (fderiv ℝ φ) x (basisVec i) (basisVec i) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := h.fderiv_right (by simp)
  have hd' := (hd.differentiable (by simp) x).hasFDerivAt
  have he := hd'.clm_apply (hasFDerivAt_const (basisVec i) x)
  unfold dx
  rw [he.fderiv]
  simp

theorem lap_dx (h : ContDiff ℝ ∞ φ) (x : Plane) :
    lap φ x = dx 0 (dx 0 φ) x+dx 1 (dx 1 φ) x := by
  rw [lap,Fin.sum_univ_two,dx_apply _ h,dx_apply _ h]

theorem dx_mul (i : Fin 2) (h : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) :
    dx i (φ*ψ) = dx i φ * ψ + φ * dx i ψ := by
  funext x
  have hf := (h.differentiable (by simp) x).hasFDerivAt
  have hg := (g.differentiable (by simp) x).hasFDerivAt
  unfold dx
  rw [(hf.mul hg).fderiv]
  simp [mul_comm,add_comm]

theorem dx_add (i : Fin 2) (h : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) :
    dx i (φ+ψ) = dx i φ+dx i ψ := by
  funext x
  have hf := (h.differentiable (by simp) x).hasFDerivAt
  have hg := (g.differentiable (by simp) x).hasFDerivAt
  unfold dx
  rw [(hf.add hg).fderiv]
  rfl

theorem second_mul (i : Fin 2) (h : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (x : Plane) :
    dx i (dx i (φ*ψ)) x =
      dx i (dx i φ) x*ψ x + 2*dx i φ x*dx i ψ x + φ x*dx i (dx i ψ) x := by
  rw [dx_mul i h g,dx_add (φ := dx i φ * ψ) (ψ := φ * dx i ψ) i ((dx_smooth i h).mul g) (h.mul (dx_smooth i g)),
    dx_mul i (dx_smooth i h) g,dx_mul i h (dx_smooth i g)]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

theorem lap_product (h : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (x : Plane) :
    lap (φ*ψ) x = lap φ x*ψ x +
      2*(dx 0 φ x*dx 0 ψ x+dx 1 φ x*dx 1 ψ x) + φ x*lap ψ x := by
  rw [lap_dx (φ := φ*ψ) (h.mul g),lap_dx h,lap_dx g,second_mul _ h g,second_mul _ h g]
  ring

#print axioms dx_smooth
#print axioms dx_apply
#print axioms lap_dx
#print axioms dx_mul
#print axioms dx_add
#print axioms second_mul
#print axioms lap_product

end Helmholtz.Direct.Comparison
end
