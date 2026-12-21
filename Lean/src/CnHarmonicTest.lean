import CnInteraction
import HarmonicCircle

/-!
Proposition 3.3. Check the weak harmonic condition on B₇ without a hidden
boundary condition on the initial datum. Integration by parts here uses
bilinear tests, so no conjugation of the exponent is introduced.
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


variable {φ : Field}

theorem via_dir (A : Exponent) (i : Fin 2) (h : ContDiff ℝ ∞ φ)
    (hs : ∀ x, 7 < ‖x‖ → φ x = 0) :
    Integrable (fun x ↦ dx i φ x*plane A x) ∧
    (∫ x, dx i φ x*plane A x) = -(A (basisVec i)*(∫ x, φ x*plane A x)) := by
  have hc := (dx_smooth i h).continuous
  have hi : Integrable (fun x ↦ φ x*plane A x) :=
    disk_integrable (h.continuous.mul (plane_cont A))
      (fun x hx ↦ by rw [hs x hx,zero_mul])
  have hd (x) (hx : 7 < ‖x‖) : dx i φ x = 0 := dir_off (basisVec i) hs hx
  have hj : Integrable (fun x ↦ dx i φ x*plane A x) :=
    disk_integrable (hc.mul (plane_cont A)) (fun x hx ↦ by rw [hd x hx,zero_mul])
  have hh : (∫ x, dx i φ x*plane A x + A (basisVec i)*(φ x*plane A x)) = 0 := by
    refine integral_direction_zero (basisVec i) hi ?_ (hj.add (hi.const_mul _)) ?_
    · exact (hc.mul (plane_cont A)).add
        (continuous_const.mul (h.continuous.mul (plane_cont A)))
    · intro x t
      convert! (line_deriv (h.differentiable (by simp)) x (basisVec i) t).mul
        (plane_deriv A x (basisVec i) t) using 1
      <;> simp only [dx,Helmholtz.WaveWindow.FirstWave.PlanarTests.dir] <;> ring
  rw [integral_add hj (hi.const_mul _),integral_const_mul] at hh
  exact ⟨hj,eq_neg_of_add_eq_zero_left hh⟩

theorem via_second (A : Exponent) (i : Fin 2) (h : Here 7 φ) :
    Integrable (fun x ↦ dx i (dx i φ) x*plane A x) ∧
      (∫ x, dx i (dx i φ) x*plane A x) =
        A (basisVec i)^2*(∫ x, φ x*plane A x) := by
  have hs (x) (hx : 7 < ‖x‖) := (vanishing_test h hx.le).1
  obtain ⟨hi,he⟩ := via_dir A i (dx_smooth i h.1)
    (fun _ hx ↦ dir_off (basisVec i) hs hx)
  rw [(via_dir A i h.1 hs).2] at he
  exact ⟨hi,he.trans (by ring)⟩

theorem weak_plane (A : Exponent) (hA : A (basisVec 0)^2+A (basisVec 1)^2 = 0) :
    LocalEquation 7 1 0 (plane A) := by
  intro φ hφ
  obtain ⟨hi,he⟩ := via_second A 0 hφ
  obtain ⟨hj,hf⟩ := via_second A 1 hφ
  have ht : zeroTest ((fun x ↦ dx 0 (dx 0 φ) x*plane A x)+
      fun x ↦ dx 1 (dx 1 φ) x*plane A x) := by
    refine ⟨hi.add hj,?_⟩
    simp only [Pi.add_apply]
    rw [integral_add hi hj,he,hf,← add_mul,hA,zero_mul]
  have hh := ht.scale (-1)
  convert! hh using 1
  funext x
  simp only [Pi.add_apply,lap_dx hφ.1]
  ring

theorem plane_mem (A : Exponent) : MemLp (plane A) 2 (volume.restrict (ball 7)) := by
  have hm : AEStronglyMeasurable (plane A) (volume.restrict (ball 7)) :=
    (plane_cont A).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hm).mpr
    ((((plane_cont A).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:Plane) 7)).mono_set Metric.ball_subset_closedBall)

#print axioms via_dir
#print axioms via_second
#print axioms weak_plane
#print axioms plane_mem

end Helmholtz.Direct.Comparison
end
