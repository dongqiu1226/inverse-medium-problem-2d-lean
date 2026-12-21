import FinishB3Lift
import FinishB2Rect

/-! Bounds on the three raw scalar fields, plus identification of the
signed density with the solution of the initial Jacobi equation. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.WKB
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Incoming.Boundary Incoming.Boundary.Flow Defect Defect.Cone
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {r R D Z c : ℝ}
  {i : S} {x y : Plane} {p : Source i.val y r D}

theorem Geometry.raw_common (h : Geometry hs R) (hm : MetricJets S 5 0)
    (hr : 0 < r) (hc : 0 < c) (hM : Margin S r D c)
    (hD : 1 ≤ D) (hR : D < R) (hZ : Z < D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (i : S) (y : Plane) (p : Source i.val y r D),
      1 ≤ ‖y‖ → ‖y‖ < D → OrbitLaw i.val y p.X → RawBounds p Z A := by
  obtain ⟨ht,_,hl,hb⟩ := h.fields hm hr hc hR
  obtain ⟨A,hA,ha⟩ := rect_section ht
  obtain ⟨B,hB,ha'⟩ := rect_section hl
  obtain ⟨C,hC,ha''⟩ := rect_section hb
  refine ⟨A+B+C,by positivity,?_⟩
  intro i y p hy hY ho
  have hpair (x : Plane) (hx : x ∈ field y r Z) : (y,x) ∈ ball (0:Joint) D :=
    mem_ball_zero_iff.mpr (by rw [Prod.norm_def]; exact max_lt hY (hx.2.trans hZ))
  have he (x : Plane) (hx : x ∈ field y r Z) :=
    h.at_source (p:=p) (i:=i) hm hr hc hM hD hR hy hY ho
      (x:=x) ⟨hx.1,hx.2.trans hZ⟩
  exact ⟨(ha i y _ (field_open _ _ _) hpair p.timeField fun x hx => (he x hx).1).enlarge
      (by linarith),
    (ha' i y _ (field_open _ _ _) hpair p.lead fun x hx => (he x hx).2.1).enlarge
      (by linarith),
    (ha'' i y _ (field_open _ _ _) hpair p.correct fun x hx => (he x hx).2.2).enlarge
      (by linarith)⟩

theorem Geometry.jac_common (h : Geometry hs R) (hm : MetricJets S 5 0)
    (hr : 0 < r) (hc : 0 < c) (hM : Margin S r D c)
    (hD : 1 ≤ D) (hR : D < R) (g : Crop y Z D)
    (hy : 1 ≤ ‖y‖) (hY : ‖y‖ < D) (ho : SmoothFan i.val y p.X)
    (hx : x ∈ field y r Z) :
    spreading i.val y x = densityAt hs hr hc i (y,x) := by
  obtain ⟨⟨u,θ⟩,hu,he⟩ := p.onto x ⟨hx.1,hx.2.trans g.outside⟩
  change p.X u θ = x at he
  subst x
  have hd := smaller (h.disk i).simple hD hR.le
  have hv : ValidPair i.val D y (p.X u θ) := ⟨hd,hY.le,(p.image _ hu).2.le⟩
  have hn : ContDiff ℝ 4 i.val.n := contDiff_iff_contDiffAt.mpr
    fun x => (Jets.down hm).regular i x (mem_univ _)
  have hq := node_at_ray (p:=p) hr ho.orbit hd hY hu
  rw [ho.orbit.density hy hn hv (p.polar g hu hx.2)
    (ho.equation hy (hn.of_le (by norm_num)) u θ),densityAt,hq]
  exact (h.trace_transport (p:=p) (i:=i) hm hc hM hy hY ho.orbit hu).1

#print axioms Geometry.raw_common
#print axioms Geometry.jac_common
end Helmholtz.Simple.Upper.Uniform
end
