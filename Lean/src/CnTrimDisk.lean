import CnLocalGraph
import CnIntrinsic

/-!
Lemma 3.1, lines 618–620. Choose the L² jet values by restriction and
zero extension. The cut L² representatives are unique. No weak derivative
of the discontinuous cutoff is taken.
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

open Helmholtz.WaveWindow.FirstWave.PlanarTests (mult mult_ae mult_bound multField)


def diskMask (r : ℝ) := (ball r).indicator (fun _ ↦ (1:ℝ))

theorem diskMask_meas (r : ℝ) : Measurable (diskMask r) :=
  measurable_const.indicator measurableSet_ball

theorem diskMask_le (r : ℝ) (x : Plane) : |diskMask r x| ≤ 1 := by
  by_cases h : x ∈ ball r <;> simp [diskMask,h]

def trim (r : ℝ) : Space →L[ℂ] Space := mult (diskMask_meas r) (diskMask_le r)

variable {r : ℝ} {u v : Space} {f : Field}

theorem trim_ae (r : ℝ) (u : Space) :
    (fun x ↦ trim r u x) =ᵐ[volume] (ball r).indicator (fun x ↦ u x) := by
  filter_upwards [mult_ae (diskMask_meas r) (diskMask_le r) u] with x hx
  change trim r u x = _ at hx
  rw [hx]
  by_cases h : x ∈ ball r <;> simp [multField,diskMask,h]

theorem trim_norm (r : ℝ) (u : Space) : ‖trim r u‖ ≤ ‖u‖ :=
  (mult_bound (diskMask_meas r) (diskMask_le r) u).trans_eq (one_mul _)

theorem trim_same (r : ℝ) (u : Space) : SameDisk r u (trim r u) := by
  filter_upwards [trim_ae r u] with x hx hr
  rw [hx,indicator_of_mem (mem_ball.mpr hr)]

theorem trim_eq_iff : trim r u = trim r v ↔ SameDisk r u v := by
  constructor
  · intro he
    filter_upwards [trim_same r u,trim_same r v] with x hx hy hr
    rw [hx hr,he,hy hr]
  · intro he
    apply Lp.ext
    filter_upwards [he,trim_ae r u,trim_ae r v] with x hh hx hy
    rw [hx,hy]
    by_cases h : x ∈ ball r
    · rw [indicator_of_mem h,indicator_of_mem h,hh (mem_ball.mp h)]
    · rw [indicator_of_notMem h,indicator_of_notMem h]

theorem trim_id (r : ℝ) (u : Space) : trim r (trim r u) = trim r u :=
  trim_eq_iff.mpr (trim_same _ _).symm

theorem onBall_same (r : ℝ) (hc : Continuous f) : SameDisk r f (onBall r f hc) := by
  filter_upwards [ball_ae r f hc] with x hx hr
  rw [hx,indicator_of_mem (mem_ball.mpr hr)]

theorem trim_rep (hc : Continuous f) (he : SameDisk r u f) :
    trim r u = onBall r f hc := by
  apply Lp.ext
  filter_upwards [trim_ae r u,ball_ae r f hc,he] with x hx hy hh
  rw [hx,hy]
  by_cases h : x ∈ ball r
  · rw [indicator_of_mem h,indicator_of_mem h,hh (mem_ball.mp h)]
  · rw [indicator_of_notMem h,indicator_of_notMem h]

theorem SameDisk.shrink {R : ℝ} {u v : Field} (h : SameDisk R u v)
    (hr : r ≤ R) : SameDisk r u v := by
  filter_upwards [h] with x hx he
  exact hx (he.trans_le hr)

theorem WeakPartial.trimmed {i : Fin 2} (h : WeakPartial r i f u) :
    WeakPartial r i f (trim r u) := by
  intro φ hφ
  apply (h _ hφ).change
  filter_upwards [trim_same r u] with x hx
  rcases lt_or_ge ‖x‖ r with hh|hh
  · rw [hx hh]
  · rw [(vanishing_test hφ hh).1,mul_zero,mul_zero]

#print axioms diskMask_meas
#print axioms diskMask_le
#print axioms trim_ae
#print axioms trim_norm
#print axioms trim_same
#print axioms trim_eq_iff
#print axioms trim_id
#print axioms onBall_same
#print axioms trim_rep
#print axioms SameDisk.shrink
#print axioms WeakPartial.trimmed

end Helmholtz.Direct.Comparison
end
