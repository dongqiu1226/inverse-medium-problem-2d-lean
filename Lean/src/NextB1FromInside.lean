import NextB1ArcSelector

/-! For each optical unit velocity at an interior point, go backwards
to the first hit and then relaunch in the positive direction. Time
translation recovers the original orbit for every real time. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution components)
open Helmholtz.Simple.Rigidity (arcTangent)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2600000

variable {n : Medium} {b u : ℝ} {x v : Plane} {Z : Orbit}

def hitPoint (b : ℝ) (n : Medium) (x v : Plane) :=
  (traceRay n x v (exitAt b n x v)).1

def returnV (b : ℝ) (n : Medium) (x v : Plane) :=
  (exitAt b n x v)⁻¹ • velocity n (hitPoint b n x v) x

def launchAt (b : ℝ) (n : Medium) (x v : Plane) : ArcPair :=
  let s := marked b (hitPoint b n x v)
  (s,inner ℝ (returnV b n x v) (arcTangent b s))

theorem InteriorShot.valid (h : InteriorShot b n x v) :
    ValidPair n b x (hitPoint b n x v) :=
  ⟨h.simple,h.inner.le,h.hit.2.le⟩

theorem InteriorShot.distinct (h : InteriorShot b n x v) : x ≠ hitPoint b n x v :=
  fun he => h.inner.ne ((congrArg norm he).trans h.hit.2)

theorem InteriorShot.outgoing (h : InteriorShot b n x v) :
    link n x (hitPoint b n x v) = rescaleOrbit (exitAt b n x v) (traceRay n x v) :=
  h.valid.eq (scale_orbit h.sol _) (by simp [rescaleOrbit,hitPoint])

theorem InteriorShot.returnV_eq (h : InteriorShot b n x v) :
    returnV b n x v = -(traceRay n x v (exitAt b n x v)).2 := by
  rw [returnV,velocity,h.valid.reverse,h.outgoing,back,sub_zero,rescaleOrbit,
    mul_one,smul_neg,inv_smul_smul₀ h.hit.1.ne']

theorem InteriorShot.inward (h : InteriorShot b n x v) :
    Inner.inner ℝ (hitPoint b n x v) (returnV b n x v) < 0 := by
  rw [returnV,real_inner_smul_right]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr h.hit.1)
    (h.valid.flip.inward h.outer h.distinct.symm h.hit.2)

theorem InteriorShot.length (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1) :
    distance n x (hitPoint b n x v) = exitAt b n x v := by
  rw [distance,velocity,h.outgoing,rescaleOrbit,mul_zero,h.sol.1,initialSpeed,norm_smul,
    Real.norm_eq_abs,abs_of_pos h.hit.1]
  change Real.sqrt (n.n x) * (exitAt b n x v * ‖v‖) = _
  rw [mul_left_comm,show Real.sqrt (n.n x)*‖v‖ = 1 from hv,mul_one]

theorem InteriorShot.return_unit (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1) :
    ‖returnV b n x v‖ = 1 := by
  have hh := h.valid.symmetric.symm.trans (h.length hv)
  have he : n.n (hitPoint b n x v) = 1 :=
    n.exterior _ (h.outer.le.trans_eq h.hit.2.symm)
  rw [distance,initialSpeed,he,Real.sqrt_one,one_mul] at hh
  rw [returnV,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.hit.1),hh,
    inv_mul_cancel₀ h.hit.1.ne']

theorem InteriorShot.launch (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1) :
    let q := launchAt b n x v
    q ∈ incomingWindow b ∧ b • radial (q.1/b) = hitPoint b n x v ∧
      entryVelocity b q = returnV b n x v := by
  obtain ⟨hm,he⟩ := marked_spec (zero_lt_one.trans h.outer)
    (show ‖hitPoint b n x v‖ = b from h.hit.2)
  have hi := h.inward
  have hq := incoming_frame h.outer (h.return_unit hv)
    (s:=marked b (hitPoint b n x v)) (by rw [he]; exact hi)
  exact ⟨⟨hm,hq.1⟩,(position_eq _ _).trans he,hq.2⟩

def translate (Z : Orbit) (u : ℝ) : Orbit := fun t => Z (u+t)

theorem translate_sol (hz : solution n x v Z) (u : ℝ) :
    solution n (Z u).1 (Z u).2 (translate Z u) := by
  refine ⟨by simp [translate],?_⟩
  intro t
  simpa only [translate,Function.comp_def,one_smul] using!
    (hz.2 (u+t)).scomp t ((hasDerivAt_id' t).const_add u)

theorem InteriorShot.relaunch (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1) :
    actualFlow b n (launchAt b n x v) =
      rescaleOrbit (-1) (translate (traceRay n x v) (exitAt b n x v)) := by
  obtain ⟨hq,hx,he⟩ := h.launch hv
  have hf : flight n b (launchAt b n x v) := all_flights h.outer h.simple _ hq.2
  have hu := hf.start
  rw [hx,he,h.returnV_eq] at hu
  have hz := scale_orbit (translate_sol h.sol (exitAt b n x v)) (-1)
  rw [neg_one_smul] at hz
  exact phase_uniqueness h.simple.2.1 hu.2 hz.2 (hu.1.trans hz.1.symm)

theorem InteriorShot.relaunch_state (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1) :
    actualFlow b n (launchAt b n x v) (exitAt b n x v) = (x,-v) := by
  rw [h.relaunch hv,rescaleOrbit,translate,neg_one_mul,add_neg_cancel,h.sol.1,neg_one_smul]

#print axioms InteriorShot.launch
#print axioms InteriorShot.relaunch_state
end Helmholtz.Simple.Upper.Incoming.Boundary
end
