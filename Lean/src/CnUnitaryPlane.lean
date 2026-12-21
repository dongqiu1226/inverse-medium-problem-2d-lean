import CnPlaneWeight
import CnHarmonicChoice

/-!
The weak extension will be tested on an unrestricted smooth plane wave.
Use the same partial derivatives as in the disk equation. The sign and
all basis vectors are fixed by the unitary transform in line 664.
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

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)

open Helmholtz.Concentration (basisVec)
open Helmholtz.WaveWindow.FirstWave.PlanarTests (line_deriv dir_off integral_direction_zero disk_integrable)
open Helmholtz.WaveWindow.FirstWave.CommonDisk
  (Exponent plane plane_cont plane_deriv coord first second pair_square pair_norm)


def planeExponent (ξ : Plane) : Exponent :=
  (-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))

theorem planeExponent_eval (ξ x : Plane) :
    planeExponent ξ x = -Complex.I*(inner ℝ x ξ : ℂ) := by
  change -Complex.I*(inner ℝ ξ x : ℂ) = _
  rw [real_inner_comm]

theorem planeExponent_axis (ξ : Plane) (i : Fin 2) :
    planeExponent ξ (basisVec i) = -Complex.I*(ξ i : ℂ) := by
  rw [planeExponent_eval]
  fin_cases i <;> simp [basisVec,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]

theorem planeExponent_sq (ξ : Plane) :
    planeExponent ξ (basisVec 0)^2+planeExponent ξ (basisVec 1)^2 =
      -((‖ξ‖^2:ℝ):ℂ) := by
  have hu : ‖ξ‖^2 = ξ 0^2+ξ 1^2 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_two]
    simp [Real.inner_apply,sq]
  rw [planeExponent_axis,planeExponent_axis,hu]
  push_cast
  simp only [mul_pow,neg_sq,Complex.I_sq]
  ring

theorem plane_smooth (A : Exponent) : ContDiff ℝ ∞ (plane A) := by
  unfold plane
  exact A.contDiff.cexp

theorem dx_plane (A : Exponent) (i : Fin 2) (x : Plane) :
    dx i (plane A) x = A (basisVec i)*plane A x := by
  have hh := line_deriv ((plane_smooth A).differentiable (by simp)) x (basisVec i) 0
  simpa only [zero_smul,add_zero,dx,Helmholtz.WaveWindow.FirstWave.PlanarTests.dir]
    using hh.unique (plane_deriv A x (basisVec i) 0)

theorem dx_twice (A : Exponent) (i : Fin 2) (x : Plane) :
    dx i (dx i (plane A)) x = A (basisVec i)^2*plane A x := by
  let e := basisVec i
  have hh := line_deriv ((dx_smooth i (plane_smooth A)).differentiable (by simp)) x e 0
  have hk : HasDerivAt (fun s : ℝ ↦ dx i (plane A) (x+s • e))
      (A e*(A e*plane A (x+(0:ℝ) • e))) 0 := by
    simp_rw [dx_plane]
    exact (plane_deriv A x e 0).const_mul (A e)
  simpa only [zero_smul,add_zero,e,sq,mul_assoc,dx,
    Helmholtz.WaveWindow.FirstWave.PlanarTests.dir] using hh.unique hk

theorem plane_lap (ξ x : Plane) :
    lap (plane (planeExponent ξ)) x =
      -((‖ξ‖^2:ℝ):ℂ)*plane (planeExponent ξ) x := by
  rw [lap_dx (plane_smooth _),dx_twice,dx_twice,← add_mul,planeExponent_sq]

theorem hat_plane (u : Field) (ξ : Plane) :
    hat u ξ = ((2*π:ℝ):ℂ)⁻¹ * ∫ x, u x * plane (planeExponent ξ) x := by
  rw [hat]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [plane,planeExponent_eval,mul_comm]

#print axioms planeExponent_eval
#print axioms planeExponent_axis
#print axioms planeExponent_sq
#print axioms plane_smooth
#print axioms dx_plane
#print axioms dx_twice
#print axioms plane_lap
#print axioms hat_plane

end Helmholtz.Direct.Comparison
end
