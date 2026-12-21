import FinishB3Raw
import FinishB4Slab
import FinishB4Stitch

/-! The real readout on the observation circle and the raw correction
on the moving chart have one common representative in both variables. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.Stationary (Controlled)
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_continuous)
open Incoming.Boundary Defect Defect.Cone
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {s : Survey}
  {γ R D c : ℝ} {k : ℕ} {f : ↥S → Joint → ℝ} {i : S}

theorem pair_ball {x y : Plane} (hx : ‖x‖ < D) (hy : ‖y‖ < D) :
    (x,y) ∈ ball (0:Joint) D :=
  mem_ball_zero_iff.mpr (by rw [Prod.norm_def]; exact max_lt hx hy)

theorem Jets.circle (h : Jets k 0 (Metric.ball 0 D) f) (hb : s.b < D) :
    ∃ C, ∀ (i : S) (x : Plane), x ∈ Metric.ball (0:Plane) s.D →
      Controlled k C (fun t => f i (pole s t,x)) := by
  have hp := zero_lt_one.trans (s.hd.trans s.hb)
  have he := site_jets (n:=k) (ι:=↥S) s.D hp le_rfl zero_le_one
  have hm : Jets k 0 (cylinder s.D) (fun _ : S => backwardSite s.b) :=
    (he.linear (cylinder_open _) (ContinuousLinearMap.snd ℝ Plane Plane)).prod
      (cylinder_open _) (he.linear (cylinder_open _) (ContinuousLinearMap.fst ℝ Plane Plane))
  have hv : MapsTo (backwardSite s.b) (cylinder s.D) (Metric.ball (0:Joint) D) :=
    fun p hP => pair_ball ((pole_norm s p.2).trans_lt hb)
      ((mem_ball_zero_iff.mp hP.1).trans (s.hb.trans hb))
  have hu := h.pull (cylinder_open _) hm (fun _ => hv)
  obtain ⟨C,hC,hb'⟩ := hu.all_bounds
  refine ⟨C,?_⟩
  intro i x hx
  exact controlled_section (f:=fun p => f i (backwardSite s.b p))
    (fun t => ⟨hu.regular i (x,t) ⟨hx,mem_univ _⟩,hb' i (x,t) ⟨hx,mem_univ _⟩⟩)

abbrev layout (d : Collar hs γ) := standard (s:=reference d) d rfl

theorem in_field (d : Collar hs γ) {x : Plane}
    (hx : x ∈ ball (0:Plane) (reference d).D) (t : ℝ) :
    x ∈ field (pole (reference d) t) (layout d).r (layout d).Z := by
  have he := norm_sub_norm_le (pole (reference d) t) x
  rw [norm_sub_rev,pole_norm] at he
  have h₁ : ‖x‖ < 1+γ/2 := mem_ball_zero_iff.mp hx
  change 1+γ - ‖x‖ ≤ _ at he
  change γ/16 < _ ∧ ‖x‖ < 1+15*γ/4
  constructor <;> linarith [d.pos]

theorem Geometry.readable (h : Geometry hs R) (hm : MetricJets S 5 0)
    (d : Collar hs γ) (hc : 0 < c) (hM : Margin S (layout d).r (layout d).R c)
    (hR : (layout d).R < R) (hn : ContDiff ℝ 5 i.val.n) :
    Measurable (Function.uncurry ((reference d).correct i.val)) := by
  let s := reference d
  let g := layout d
  let F := secondAt hs g.small hc
  let U := {p : Site | p.1 ∈ field (pole s p.2) g.r g.R}
  have hD : 1 ≤ g.R := (s.hd.trans (s.hb.trans (Recorded.size g))).le
  have ht : Jets 1 0 (ball 0 g.R) F := (h.fields hm g.small hc hR).2.2.2
  have hp : Continuous (fun p : Site => (pole s p.2,p.1)) :=
    ((boundary_continuous s.b).comp continuous_snd).prodMk continuous_fst
  have hv : ContinuousOn (fun p : Site => F i (pole s p.2,p.1)) U := by
    intro p hP
    exact ((ht.regular i _ (pair_ball ((pole_norm s _).trans_lt (Recorded.size g))
      hP.2)).continuousAt.comp (f:=fun p : Site => (pole s p.2,p.1)) hp.continuousAt).continuousWithinAt
  apply measurable_correction d i.property hn
  apply hv.congr
  intro p hP
  let q := chosen (s:=s) d rfl i.property hn p.2
  exact (h.at_source (i:=i) (p:=q) hm g.small hc hM hD hR (Recorded.base_large s p.2)
    ((pole_norm s _).trans_lt (Recorded.size g))
    (chosen_regular (s:=s) d rfl i.property hn p.2).orbit hP).2.2

#print axioms Geometry.readable
end Helmholtz.Simple.Upper.Uniform
end
