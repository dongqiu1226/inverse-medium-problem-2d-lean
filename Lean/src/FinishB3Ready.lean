import FinishB3Readout
import FinishB3Observation

/-! §5, geometry on the smoothed family. The fixed collar determines
all radii. The estimates are obtained before any choice of angular
patch, envelope constant, frequency or convolution scale. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Paper.Stationary (Controlled)
open Incoming.Boundary Defect Defect.Cone
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {γ R A c : ℝ}

theorem Geometry.circle_bounds (h : Geometry hs R) (hm : MetricJets S 5 0)
    (d : Collar hs γ) (hc : 0 < c) (hM : Margin S (layout d).r (layout d).R c)
    (hR : (layout d).R < R) :
    let s := reference d
    ∃ J B, ∀ m ∈ S, ∀ x ∈ ball (0:Plane) s.D,
      Controlled 3 J ((s.model m).fromBoundary x) ∧ Controlled 1 B (s.correct m x) := by
  let g := layout d
  let s := reference d
  have hD : 1 ≤ g.R := (s.hd.trans (s.hb.trans (Recorded.size g))).le
  obtain ⟨_,hJ,_,hB⟩ := h.fields hm g.small hc hR
  obtain ⟨J,hj⟩ := hJ.circle (Recorded.size g)
  obtain ⟨B,hb⟩ := hB.circle (Recorded.size g)
  refine ⟨J,B,?_⟩
  intro m hS x hx
  let i : S := ⟨m,hS⟩
  have hn : ContDiff ℝ 5 i.val.n :=
    contDiff_iff_contDiffAt.mpr fun z => hm.1 i z (mem_univ _)
  let Q := chosen (s:=s) d rfl hS hn
  have hY (t : ℝ) : ‖pole s t‖ < g.R := (pole_norm s _).trans_lt (Recorded.size g)
  constructor
  · have he : (s.model m).fromBoundary x =
        fun t => densityAt hs g.small hc i (pole s t,x) := by
      funext t
      have hh : s.b < 1+3*γ := by change 1+γ < _; linarith [d.pos]
      have hv := (mem_ball_zero_iff.mp hx).trans s.hb
      have hu : pole s t ≠ x :=
        fun e => hv.ne ((congrArg norm e.symm).trans (pole_norm s t))
      change localJ (1+3*γ) m (pole s t) x = _
      rw [localJ_eq ((pole_norm s t).trans_lt hh) (hv.trans hh) hu]
      exact h.jac_common (i:=i) (p:=Q t) hm g.small hc hM hD hR (g.crop t)
        (Recorded.base_large s t) (hY t) (chosen_regular (s:=s) d rfl hS hn t)
        (in_field d hx t)
    rw [he]
    exact hj i x hx
  have he : s.correct m x = fun t => secondAt hs g.small hc i (pole s t,x) := by
    funext t
    have hF := in_field d hx t
    have hF' : x ∈ field (pole s t) g.r g.R := ⟨hF.1,hF.2.trans g.chart⟩
    exact (chosen_value (s:=s) d rfl hS hn x t).trans
      (((Q t).beam_agrees (g.crop t) hF).2.2.trans
        (h.at_source (i:=i) (p:=Q t) hm g.small hc hM hD hR (Recorded.base_large s t)
          (hY t) (chosen_regular (s:=s) d rfl hS hn t).orbit hF').2.2)
  rw [he]
  exact hb i x hx

theorem reference_bounds (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) : JetBounds d := by
  let s := reference d
  let g := layout d
  have h : Geometry hs (1+4*γ) := ⟨hne,d.simple⟩
  have hm := fifth hf
  have hD : 1 ≤ g.R := (s.hd.trans (s.hb.trans (Recorded.size g))).le
  have hR : g.R < 1+4*γ := by change 1+31*γ/8 < _; linarith [d.pos]
  have h₁ : 1+3*γ/4 < s.b := by change _ < 1+γ; linarith [d.pos]
  have h₂ : s.b < 1+4*γ := (Recorded.size g).trans hR
  obtain ⟨H,hH,hh⟩ := h.mixed (s:=s) h₁ h₂ hf
  obtain ⟨c,hc,hM⟩ := h.margin hm g.small hD hR
  obtain ⟨J,B,hb⟩ := h.circle_bounds hm d hc hM hR
  obtain ⟨A',ha,hw⟩ := h.raw_common hm g.small hc hM hD hR g.chart
  have hn : ∀ m ∈ S, ContDiff ℝ 5 m.n :=
    fun m hS => by simpa using contDiff_infty.mp (hf m hS).1 5
  refine ⟨H,J,B,A',hH,ha,hn,fun m hS => (hh m hS).1,fun m hS => (hh m hS).2,
    h.joint_slab (s:=s) h₂,?_,hb,?_⟩
  · intro m hS
    exact h.readable (i:=⟨m,hS⟩) hm d hc hM hR (hn m hS)
  intro m hS t
  exact hw ⟨m,hS⟩ (pole s t) (chosen (s:=s) d rfl hS (hn m hS) t)
    (Recorded.base_large s t) ((pole_norm s _).trans_lt (Recorded.size g))
    (chosen_regular (s:=s) d rfl hS (hn m hS) t).orbit

#print axioms Geometry.circle_bounds
#print axioms reference_bounds
#print axioms reference_times
end Helmholtz.Simple.Upper.Uniform
end
