import FinishB3Every

/-! §5, correction in the optical parametrix. A joint real-valued
representative follows from continuity only on the open source field.
Near a moving pole use a translation of a fixed regular core, and near
the exterior boundary use the strict support margin of the outer bump. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Simple.PhaseLift.Single (boundary_continuous)
open Incoming.Boundary (Collar reference)
open Defect (pole)
open Defect.Cone
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

theorem core_translation {r : ℝ} (hr : 0 < r) (x y : Plane) :
    coreValue y hr x = coreValue 0 hr (x-y) := by
  simp only [coreValue,Defect.Cone.inner,ContDiffBump.toFun,Function.comp_apply,sub_zero]

theorem continuous_correction {S : Set Medium} {hs : SimpleFamily S} {γ : ℝ} {n : Medium}
    (d : Collar hs γ) (hn : n ∈ S) (hsmooth : ContDiff ℝ 5 n.n)
    (h : ContinuousOn (fun p : Site =>
      (chosen d (s:=reference d) rfl hn hsmooth p.2).correct p.1)
      {p : Site | p.1 ∈ field (pole (reference d) p.2) (γ/16) (1+31*γ/8)}) :
    Continuous (Function.uncurry ((reference d).correct n)) := by
  let s := reference d
  let g := standard (s:=s) d rfl
  let u := chosen (s:=s) d rfl hn hsmooth
  let Y := fun p : Site => p.1-pole s p.2
  let V := {p : Site | p.1 ∈ field (pole s p.2) g.r g.R}
  let f := fun p : Site => (u p.2).correct p.1
  have hc : Continuous Y := continuous_fst.sub ((boundary_continuous s.b).comp continuous_snd)
  have ho : IsOpen V :=
    (isOpen_lt (continuous_const (y:=g.r)) hc.norm).inter
      (isOpen_lt continuous_fst.norm (continuous_const (y:=g.R)))
  have hf : ContinuousOn f V := h
  let B := (g.crop 0).outer
  have hB : Continuous (fun p : Site => B p.1) := (B.contDiff (n:=1)).continuous.comp continuous_fst
  have he (p : Site) : Function.uncurry (s.correct n) p =
      (u p.2).stitchedCorrection (g.crop p.2) p.1 :=
    chosen_value (s:=s) d rfl hn hsmooth p.1 p.2
  have ha (p : Site) (hp : g.r < ‖Y p‖) :
      Function.uncurry (s.correct n) p = B p.1 * f p := by
    rw [he,Source.stitchedCorrection,if_pos hp] <;> rfl
  apply continuous_iff_continuousAt.mpr
  intro p
  rcases lt_or_ge g.r ‖Y p‖ with hr|hr
  · have ht : ∀ᶠ q in 𝓝 p, g.r < ‖Y q‖ :=
      (hc.norm.tendsto p).eventually (lt_mem_nhds hr)
    by_cases hx : ‖p.1‖ < g.R
    · have hv : p ∈ V := ⟨hr,hx⟩
      apply (hB.continuousAt.mul (hf.continuousAt (ho.mem_nhds hv))).congr_of_eventuallyEq
      exact ht.mono ha
    have hout : B.rOut < ‖p.1‖ := by
      change (g.Z+g.R)/2 < _
      linarith [(g.crop 0).outside]
    have hb : ∀ᶠ q in 𝓝 p, B.rOut < ‖q.1‖ :=
      (continuous_fst.norm.tendsto p).eventually (lt_mem_nhds hout)
    apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ht,hb] with q hq hq'
    rw [ha q hq,B.zero_of_le_dist (by rw [dist_zero_right]; exact hq'.le),zero_mul]
  have ht : ‖Y p‖ < 2*g.r := by linarith [g.small]
  have hu : Continuous (fun q => coreValue 0 g.small (Y q)) :=
    (core_regular (y:=0) g.small).continuous.comp hc
  apply hu.continuousAt.congr_of_eventuallyEq
  filter_upwards [(hc.norm.tendsto p).eventually (gt_mem_nhds ht)] with q hq
  rw [he,(u q.2).near_core (g.crop q.2) hq]
  exact core_translation g.small _ _

theorem measurable_correction {S : Set Medium} {hs : SimpleFamily S} {γ : ℝ} {n : Medium}
    (d : Collar hs γ) (hn : n ∈ S) (hsmooth : ContDiff ℝ 5 n.n)
    (h : ContinuousOn (fun p : Site =>
      (chosen d (s:=reference d) rfl hn hsmooth p.2).correct p.1)
      {p : Site | p.1 ∈ field (pole (reference d) p.2) (γ/16) (1+31*γ/8)}) :
    Measurable (Function.uncurry ((reference d).correct n)) :=
  (continuous_correction d hn hsmooth h).measurable

#print axioms continuous_correction
#print axioms measurable_correction
end Helmholtz.Simple.Upper.Uniform
end
