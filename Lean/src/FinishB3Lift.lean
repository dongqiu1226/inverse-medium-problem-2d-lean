import FinishB3Trace

/-! Normalize the launch vector only after a smooth extension of the
time coordinate across zero. For all observed rays the extension is
identically equal to the original time. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration (direction)
open Helmholtz.Concentration.BTwo (direction_unit)
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Incoming.Boundary Incoming.Boundary.Flow Defect.Cone
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {r R D c u θ : ℝ}
  {i : S} {x y : Plane} {p : Source i.val y r D}

def normalized (hr : 0 < r) (v : Joint) : Node :=
  let t := guardJ hr ‖v.2‖
  (t,v.1,t⁻¹ • v.2)

theorem normalized_smooth (hr : 0 < r) : ContDiff ℝ ∞ (normalized hr) := by
  have ht : ContDiff ℝ ∞ (fun v : Joint => guardJ hr ‖v.2‖) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (clipped_smooth (sq_pos_of_pos hr) (sq_nonneg ‖x.2‖)).comp x (contDiffAt_snd.norm_sq ℝ)
  exact ht.prodMk (contDiff_fst.prodMk
    ((ht.inv fun x => (guardJ_pos hr _).ne').smul contDiff_snd))

def nodeAt (hr : 0 < r) (m : Medium) (q : Joint) := normalized hr (initial m q)

theorem Geometry.node_est (h : Geometry hs R) (hm : MetricJets S 5 0)
    (hr : 0 < r) (hR : D < R) :
    Jets 4 0 (ball (0:Joint) D) (fun i : S => nodeAt hr i.val) :=
  (h.shoot (n:=3) hR hm le_rfl zero_le_one).finite_smooth isOpen_ball (normalized_smooth hr)

theorem node_at_ray (hr : 0 < r) (h : OrbitLaw i.val y p.X)
    (hd : SimpleDisc i.val D) (hY : ‖y‖ < D) (hu : (u,θ) ∈ p.region) :
    nodeAt hr i.val (y,p.X u θ) = rk u y θ := by
  have hv : ValidPair i.val D y (p.X u θ) := ⟨hd,hY.le,(p.image _ hu).2.le⟩
  have hl := (p.start _ hu).1.le
  have hp := hr.trans_le hl
  have he : ‖u • direction θ‖ = u := by
    rw [norm_smul,Real.norm_of_nonneg hp.le,direction_unit,mul_one]
  simp only [nodeAt,initial,normalized,vector_of_orbit h hv,he,guardJ_eq hr hl,
    inv_smul_smul₀ hp.ne',rk]

def timeAt (hr : 0 < r) (i : S) (q : Joint) := (nodeAt hr i.val q).1
def densityAt (hs : SimpleFamily S) (hr : 0 < r) (hc : 0 < c) (i : S) (q : Joint) :=
  densityGuard hc (jacMap hs i) (nodeAt hr i.val q)
def leadAt (hs : SimpleFamily S) (hr : 0 < r) (hc : 0 < c) (i : S) (q : Joint) :=
  principalNode (densityGuard hc (jacMap hs i)) (nodeAt hr i.val q)
def secondAt (hs : SimpleFamily S) (hr : 0 < r) (hc : 0 < c) (i : S) (q : Joint) :=
  correctionNode r (densityGuard hc (jacMap hs i)) (nodeAt hr i.val q)

theorem Geometry.fields (h : Geometry hs R) (hm : MetricJets S 5 0)
    (hr : 0 < r) (hc : 0 < c) (hR : D < R) :
    Jets 4 0 (ball 0 D) (timeAt (S:=S) hr) ∧
    Jets 3 0 (ball 0 D) (densityAt hs hr hc) ∧
    Jets 3 0 (ball 0 D) (leadAt hs hr hc) ∧
    Jets 1 0 (ball 0 D) (secondAt hs hr hc) := by
  have ht := h.node_est hm hr hR
  have hj := h.jac_est hm
  exact ⟨ht.linear isOpen_ball (ContinuousLinearMap.fst ℝ ℝ Joint),
    (hj.guard hc).pull isOpen_ball ht.down,(hj.principal hc).pull isOpen_ball ht.down,
    (hj.correction hc r).pull isOpen_ball (ht.shrink (by decide))⟩

theorem Geometry.at_source (h : Geometry hs R) (hm : MetricJets S 5 0)
    (hr : 0 < r) (hc : 0 < c) (hM : Margin S r D c)
    (hD : 1 ≤ D) (hR : D < R)
    (hy : 1 ≤ ‖y‖) (hY : ‖y‖ < D) (ho : OrbitLaw i.val y p.X)
    (hx : x ∈ field y r D) :
    p.timeField x = timeAt hr i (y,x) ∧
    p.lead x = leadAt hs hr hc i (y,x) ∧
    p.correct x = secondAt hs hr hc i (y,x) := by
  obtain ⟨⟨u,θ⟩,hu,rfl⟩ := p.onto _ hx
  have ht := h.trace_transport (i:=i) (p:=p) hm hc hM hy hY ho hu
  have hs' := smaller (h.disk i).simple hD hR.le
  have hq := node_at_ray (p:=p) hr ho hs' hY hu
  have hv := p.value (u:=u) (θ:=θ) hu
  simp only [timeAt,leadAt,secondAt,hq]
  exact ⟨hv.1,hv.2.1.trans ht.2.1,hv.2.2.trans ht.2.2⟩

#print axioms Geometry.fields
#print axioms Geometry.at_source
end Helmholtz.Simple.Upper.Uniform
end
