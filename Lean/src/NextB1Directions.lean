import NextB1Conjugacy

/-! Borel representatives of endpoint arclengths and incidence factors.
There is no assumption of a globally continuous lift of either angle. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Paper.Stationary (PairX)
open Helmholtz.Paper.Stationary.Polar (arclength)
open Helmholtz.Paper.Stationary.Critical (inward normalPart)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2200000

variable {S : Set Medium} {n : Medium} {b R : ℝ} {x y v : Plane} {s : Survey}

theorem SmoothDisk.axis_cont (h : SmoothDisk n R) :
    ContinuousOn (Function.uncurry (axis n)) (openSeparated R) := by
  intro q hq
  have hh : q ∈ Flow.openPairs R :=
    ⟨mem_ball_zero_iff.mpr hq.1,mem_ball_zero_iff.mpr hq.2.1⟩
  have hv := (h.launch _ hh).continuousAt
  have hp := (Flow.valid h.simple hh).positive hq.2.2
  have hn : Continuous (fun z : Plane × Plane => n.n z.1) := n.cont.comp continuous_fst
  have hd : ContinuousAt (Function.uncurry (distance n)) q :=
    hn.sqrt.continuousAt.mul hv.norm
  exact ((hd.inv₀ hp.ne').smul hv).continuousWithinAt

theorem SmoothDisk.cosine_meas (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) :
    Measurable (Function.uncurry (guardCos b n)) := by
  have hp := zero_lt_one.trans hb
  have hc : Continuous (boundaryPoint b) :=
    continuous_iff_continuousAt.mpr fun t => (Rigidity.arc_derivative hp t).continuousAt
  have hi : Continuous (inward b) := by
    unfold inward Rigidity.arcTangent
    fun_prop
  have ha : ContinuousOn (Function.uncurry (aim b n)) (interior b) := by
    refine h.axis_cont.comp ((hc.comp continuous_snd).prodMk continuous_fst).continuousOn ?_
    intro p hp'
    have hx : ‖p.1‖ < b := hp'
    have hy := boundary_radius hp p.2
    exact ⟨hy.trans_lt hR,hx.trans hR,fun he =>
      hx.ne ((congrArg norm he.symm).trans hy)⟩
  exact cutoff_measurable (interior_open b)
    (ha.inner (𝕜:=ℝ) (hi.comp continuous_snd).continuousOn).abs

theorem SmoothDisk.side_meas (h : SmoothDisk n R) (hR : b < R) (e : Bool) :
    Measurable ((openSeparated b).indicator (fun q => side n q e)) := by
  have hc := h.axis_cont.mono (show openSeparated b ⊆ openSeparated R from
    fun _ h => ⟨h.1.trans hR,h.2.1.trans hR,h.2.2⟩)
  apply cutoff_measurable (openSeparated_open b)
  cases e
  · exact hc
  exact hc.neg

theorem opticalV_angle (hv : initialSpeed n x v = 1) :
    -opticalV n x (angle (Real.sqrt (n.n x) • -v)) = v := by
  have hp := Real.sqrt_pos.mpr (n.pos x)
  have he : ‖Real.sqrt (n.n x) • -v‖ = 1 := by
    rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos hp]
    exact hv
  rw [opticalV,(angle_spec he).2,inv_smul_smul₀ hp.ne',neg_neg]

theorem SmoothDisk.endpoint_meas (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (he : Measurable (Function.uncurry (entryAt b n))) (e : Bool) :
    Measurable (fun q => guardEnd b n q e) := by
  let W := (openSeparated b).indicator (fun q => side n q e)
  let θ := fun q : PairX => angle (Real.sqrt (n.n q.1) • -W q)
  have hm : Measurable θ := angle_measurable.comp
    (((n.cont.comp continuous_fst).sqrt.measurable).smul (h.side_meas hR e).neg)
  have hf := (he.comp (measurable_fst.prodMk hm)).fst
  have hh : (fun q => guardEnd b n q e) =
      (openSeparated b).indicator (fun q => (entryAt b n q.1 (θ q)).1) := by
    funext q
    rw [guardEnd]
    by_cases hq : q ∈ openSeparated b
    · rw [indicator_of_mem hq,indicator_of_mem hq,entryAt_val hq.1]
      have hp : ValidPair n b q.1 q.2 :=
        ⟨smaller h.simple hb.le hR.le,hq.1.le,hq.2.1.le⟩
      have hu : initialSpeed n q.1 (W q) = 1 := by
        unfold W
        rw [indicator_of_mem hq]
        cases e <;> simpa [side,initialSpeed] using hp.axis_unit hq.2.2
      rw [show -opticalV n q.1 (θ q) = W q from opticalV_angle hu]
      unfold W
      rw [indicator_of_mem hq]
      rfl
    rw [indicator_of_notMem hq,indicator_of_notMem hq]
  rw [hh]
  exact hf.indicator (openSeparated_open b).measurableSet

theorem Physical.periodic_cosine (h : Physical s R) (n : Medium) (x : Plane) :
    Function.Periodic (s.cosine n x) (arclength s.b) := by
  have hb := zero_lt_one.trans (s.hd.trans s.hb)
  intro t
  have hi : inward s.b (t+arclength s.b) = inward s.b t := by
    unfold inward Rigidity.arcTangent
    simp only [arclength,add_div,mul_div_cancel_right₀ _ hb.ne',
      Real.cos_add_two_pi,Real.sin_add_two_pi]
  rw [h.cosine]
  by_cases hx : ‖x‖ < s.b
  · rw [guardCos_eq hx,guardCos_eq hx,incidenceCos,incidenceCos,normalPart,normalPart,
      aim,aim,show boundaryPoint s.b (t+arclength s.b) = boundaryPoint s.b t from period_point s t,hi]
  simp [guardCos,interior,hx]

#print axioms SmoothDisk.endpoint_meas
#print axioms Physical.periodic_cosine
end Helmholtz.Simple.Upper.Incoming.Boundary
end
