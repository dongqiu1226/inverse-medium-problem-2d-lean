import NextB3Source

/-! A global C¹ extension of the correction for convolution. The
auxiliary source cutoff lies strictly inside the initialization radius.
The original polar expressions on the near and far overlaps are
unchanged. The field and the pole are never differentiated together. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration.BTwo (grad)
open Helmholtz.Concentration.BTwo.Ge (NearC)
open Helmholtz.Simple.OpticalWKB (rayCorrection rayWeight)
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1800000

structure Crop (y : Plane) (Z R : ℝ) : Prop where
  inside : 2*‖y‖-1 < Z
  positive : 0 < Z
  outside : Z < R

variable {n : Medium} {y z : Plane} {r Z R : ℝ}

def Crop.outer (h : Crop y Z R) : ContDiffBump (0:Plane) :=
  ⟨Z,(Z+R)/2,h.positive,by linarith [h.outside]⟩

def inner (y : Plane) (hr : 0 < r) : ContDiffBump y :=
  ⟨r/2,r,half_pos hr,half_lt_self hr⟩

def coreValue (y : Plane) (hr : 0 < r) (z : Plane) :=
  (1-inner y hr z)*flatSecondary ‖z-y‖

theorem core_regular (hr : 0 < r) : ContDiff ℝ 1 (coreValue y hr) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases he : x = y
  · subst x
    have hg : coreValue y hr =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds y (half_pos hr)] with w hw
      have h' : w ∈ closedBall y (inner y hr).rIn := ball_subset_closedBall hw
      rw [coreValue,(inner y hr).one_of_mem_closedBall h',sub_self,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hg
  have hp := norm_sub_pos_iff.mpr he
  have hv : ContDiffAt ℝ 1 (fun z => ‖z-y‖) x :=
    (contDiffAt_norm ℝ (sub_ne_zero.mpr he)).comp (f := fun z => z-y) x (contDiffAt_id.sub contDiffAt_const)
  have hw : ContDiffAt ℝ 1 (fun z => rayWeight ‖z-y‖) x :=
    (hv.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
  have hb : ContDiffAt ℝ 1 (fun z => 1-inner y hr z) x :=
    contDiffAt_const.sub (inner y hr).contDiff.contDiffAt
  exact hb.mul (contDiffAt_const.mul
    ((contDiffAt_const.mul (hv.inv hp.ne')).mul hw))

namespace Source
variable (p : Source n y r R) (h : Crop y Z R)

def covered (h : Crop y Z R) (f : ScalarField) (x : Plane) := h.outer x * f x

def stitchedCorrection (z : Plane) :=
  if r < ‖z-y‖ then covered h p.correct z else coreValue y p.small z

theorem covered_regular {f : ScalarField} {k : ℕ}
    (hf : ∀ z ∈ field y r R, NearC k f z) (hz : r < ‖z-y‖) :
    NearC k (covered h f) z := by
  by_cases he : ‖z‖ < R
  · filter_upwards [hf z ⟨hz,he⟩] with x hx
    exact h.outer.contDiff.contDiffAt.mul hx
  have hh : h.outer.rOut < ‖z‖ := by
    change (Z+R)/2 < _
    linarith [h.outside]
  have hv : covered h f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hh)] with x hx
    rw [covered,h.outer.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hx),zero_mul]
  exact (NearC.of_contDiff contDiff_const z).congr hv

theorem extension (hz : r < ‖z-y‖) :
    LocalC (covered h p.timeField) z ∧ LocalC (covered h p.lead) z := by
  have hφ := covered_regular h (k:=4) (fun w hw => (p.regular hw).1) hz
  have ha := covered_regular h (k:=3) (fun w hw => (p.regular hw).2.1) hz
  exact ⟨hφ.mono (n:=2) (by decide),ha.mono (n:=2) (by decide)⟩

theorem near_core (hz : ‖z-y‖ < 2*r) :
    p.stitchedCorrection h z = coreValue y p.small z := by
  rw [stitchedCorrection]
  split
  · rename_i h₀
    have hh : 1+‖z-y‖ < ‖y‖ := by linarith [p.inner]
    have hu : z ∈ closedBall (0:Plane) h.outer.rIn := by
      rw [mem_closedBall_zero_iff]
      change ‖z‖ ≤ Z
      have h' := norm_add_le (z-y) y
      rw [sub_add_cancel] at h'
      linarith [h.inside]
    have hv : (Helmholtz.Simple.Upper.Defect.Cone.inner y p.small).rOut ≤ dist z y := by rw [dist_eq_norm]; exact h₀.le
    rw [covered,h.outer.one_of_mem_closedBall hu,one_mul,(p.free h₀ hh).2.2,coreValue,
      (Helmholtz.Simple.Upper.Defect.Cone.inner y p.small).zero_of_le_dist hv,sub_zero,one_mul]
  rfl

theorem correction_regular : ContDiff ℝ 1 (p.stitchedCorrection h) := by
  have hc : Continuous (fun z : Plane => ‖z-y‖) := (continuous_id.sub continuous_const).norm
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_or_ge r ‖x-y‖ with hx|hx
  · have hh : p.stitchedCorrection h =ᶠ[𝓝 x] covered h p.correct := by
      filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hx)] with z hz
      exact if_pos hz
    have hv := covered_regular h (k:=1) (fun z hz => (p.regular hz).2.2) hx
    exact hv.at_point.congr_of_eventuallyEq hh
  have hx' : ‖x-y‖ < 2*r := by linarith [p.small]
  have hh : p.stitchedCorrection h =ᶠ[𝓝 x] coreValue y p.small := by
    filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds hx')] with z hz
    exact p.near_core h hz
  exact (core_regular p.small).contDiffAt.congr_of_eventuallyEq hh

def beam : Beam where
  φ := covered h p.timeField
  a := covered h p.lead
  b := p.stitchedCorrection h
  Y := grad (covered h p.timeField)
  smooth := p.correction_regular h

theorem beam_agrees (hz : z ∈ field y r Z) :
    (p.beam h).φ z = p.timeField z ∧ (p.beam h).a z = p.lead z ∧
    (p.beam h).b z = p.correct z := by
  have hh : z ∈ closedBall (0:Plane) h.outer.rIn := mem_closedBall_zero_iff.mpr hz.2.le
  simp only [beam,covered,stitchedCorrection,if_pos hz.1,h.outer.one_of_mem_closedBall hh,
    one_mul,and_self]

end Source
#print axioms core_regular
#print axioms Source.correction_regular
#print axioms Source.beam
end Helmholtz.Simple.Upper.Defect.Cone
end
