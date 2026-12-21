import NextB3Angles
import NextB1Directions

/-! Boundary fields in the same survey as the ray geometry. The
physical distance has its prescribed value off the closed disk (the
infimum of the empty set of path lengths). This matters for
measurability of the uncut edge functions. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open Helmholtz.Paper.Stationary.Critical
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Incoming.Boundary.Jets (Comparable)
open Helmholtz.Simple.Upper.Defect (pole pole_norm)
open Helmholtz.Simple.OpticalVariation (Admissible Arc disk seg length)
open MeasureTheory Filter Set Metric
open scoped Topology Real ContDiff
set_option maxHeartbeats 2200000

variable {s : Survey} {R D H J B c C : ℝ} {x : Plane} {n : Medium} {V : Directions}

theorem time_outside (s : Survey) (n : Medium) (hx : x ∉ disk s.b) (t : ℝ) :
    timeAt s n x t = 0 := by
  have he : {L : ℝ | ∃ γ : Arc, Admissible s.b x (pole s t) γ ∧
      L = length n.n γ} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨γ,hγ,_⟩
    exact hx (hγ.2.1 ▸ hγ.2.2.2 (show (0:ℝ) ∈ seg from ⟨le_rfl,zero_le_one⟩))
  change OpticalVariation.distance s.b x (pole s t) n.n = _
  rw [OpticalVariation.distance,he,Real.sInf_empty]

theorem time_measurable (h : SmoothDisk n R) (hr : s.b < R) :
    Measurable (Function.uncurry (s.model n).travel) := by
  let P := fun q : Plane × ℝ => (q.1,pole s q.2)
  have hP : Continuous P :=
    continuous_fst.prodMk ((Incoming.smooth_boundary s.b).continuous.comp continuous_snd)
  have hc : ContinuousOn (Function.uncurry (distance n)) (Flow.openPairs R) := by
    intro q hq
    exact ((n.cont.comp continuous_fst).sqrt.continuousAt.mul
      (h.launch _ hq).continuousAt.norm).continuousWithinAt
  let E := {q : Plane × ℝ | q.1 ∈ disk s.b}
  have hm : MeasurableSet E := measurableSet_closedBall.preimage measurable_fst
  have he : Function.uncurry (s.model n).travel =
      E.indicator (((Flow.openPairs R).indicator (Function.uncurry (distance n))) ∘ P) := by
    funext q
    by_cases hx : q ∈ E
    · have hy := mem_closedBall_zero_iff.mpr (pole_norm s q.2).le
      have hp : P q ∈ Flow.openPairs R :=
        ⟨closedBall_subset_ball hr hx,closedBall_subset_ball hr hy⟩
      rw [indicator_of_mem hx,Function.comp_apply,indicator_of_mem hp]
      exact h.minimum (s.hd.trans s.hb).le hr hx hy
    rw [indicator_of_notMem hx]
    exact time_outside s n hx q.2
  rw [he]
  exact ((cutoff_measurable (Flow.open_pairs R) hc).comp hP.measurable).indicator hm

theorem jacobi_floor (h : Physical s R) (hc : 0 < c) (hj : Comparable n R c C)
    (hx : x ∈ ball (0:Plane) s.D) (t : ℝ) :
    c*(s.b-s.D) ≤ (s.model n).fromBoundary x t := by
  have hb := mem_ball_zero_iff.mp hx
  have hp := pole_norm s t
  have he : pole s t ≠ x := fun he => (hb.trans s.hb).ne ((congrArg norm he.symm).trans hp)
  have hu := hp.trans_lt h.radius
  have hv := hb.trans (s.hb.trans h.radius)
  have hh := norm_add_le (pole s t-x) x
  rw [sub_add_cancel,hp] at hh
  change _ ≤ s.j n (pole s t) x
  rw [h.jacobi,localJ_eq hu hv he]
  exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans (hj _ _ hu.le hv.le he).1

def edgeCost (s : Survey) (H J B c : ℝ) :=
  max 1 (max (baseCap (c*(s.b-s.D)) J) (max B (cosCap s.c H)))

theorem edge_regular (h : Physical s R) (hd : SmoothDisk n R)
    (hv : Geodesics s n V D) (hf : Mixed (s.model n) D H)
    (hc : 0 < c) (hj : Comparable n R c C)
    (hm : Measurable (Function.uncurry (s.j n)))
    (hw : Measurable (Function.uncurry (s.correct n)))
    (hr : ∀ x ∈ ball (0:Plane) s.D, Controlled 3 J ((s.model n).fromBoundary x) ∧
      Controlled 1 B (s.correct n x))
    (ha : edgeCost s H J B c ≤ s.A) : (s.model n).Regular s.D s.A := by
  rw [edgeCost,max_le_iff,max_le_iff,max_le_iff] at ha
  have hp : Measurable (Function.uncurry (s.cosine n)) := by
    rw [h.cosine]
    exact hd.cosine_meas (s.hd.trans s.hb) h.radius
  have hq : Measurable (fun p : Plane × ℝ => s.j n (pole s p.2) p.1) :=
    hm.comp (((Incoming.smooth_boundary s.b).continuous.comp continuous_snd).prodMk
      continuous_fst).measurable
  refine ⟨ha.1,time_measurable hd h.radius,hq,hw,hp,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := hr x hx
  have hx' := ball_subset_ball hv.larger.le hx
  have h₃ := cos_ctrl hv.heading (s.hd.trans hv.larger) hv.smaller hx' s.hc hv.bound
    (hf.travel x hx').down
  have h₄ := base_ctrl (mul_pos hc (sub_pos.mpr s.hb)) h₁ (jacobi_floor h hc hj hx)
  exact ⟨h₄.mono ha.2.1,h₂.mono ha.2.2.1,h₃.mono ha.2.2.2⟩

#print axioms time_measurable
#print axioms edge_regular
end Helmholtz.Simple.Upper.Adaptive
end
