import CnEntireInput

/-!
Lemma 3.1, lines 615–620. Input before using interior elliptic estimates.
Only a whole-plane L² representative is used, its equation and zero
frequency initial values are local to the open disk of radius seven.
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


def L2Lift (n : Medium) (H : Field) (D T : ℝ) (U : ℂ → Space) :=
  Differentiable ℂ U ∧ (∀ᵐ x : Plane, ‖x‖ < 7 → U 0 x = H x) ∧
    ∀ z : ℂ, LocalEquation 7 n z (U z) ∧
      ‖U z‖ ≤ D*(1+‖z‖)*Real.exp (T*|z.im|)*diskNorm 7 H

theorem L2Lift.pair {n : Medium} {H : Field} {D T : ℝ} {U : ℂ → Space}
    (h : L2Lift n H D T U) (P : Space →L[ℂ] Space) :
    Differentiable ℂ (fun z ↦ (U z,z^2 • P (U z))) :=
  h.1.prodMk ((differentiable_id.pow 2).smul (P.differentiable.comp h.1))

#print axioms L2Lift.pair

end Helmholtz.Direct.Comparison
end
