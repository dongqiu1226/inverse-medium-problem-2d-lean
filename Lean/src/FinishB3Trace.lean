import FinishB3Margin

/-! The extended transport integrand agrees on a neighborhood of each
point of the entire integration segment. This retains its derivatives
in the direction variable, even if the segment crosses an angle seam. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration (direction)
open Helmholtz.Concentration.BTwo (direction_unit)
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.P1S5Prior (media media_spec)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.OpticalWKB (leading forcing correction primitive seed)
open Incoming.Boundary Incoming.Boundary.Flow Defect.Cone
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {r R D c u θ : ℝ}
  {i : S} {y : Plane} {p : Source i.val y r D}

def fanMap (hs : SimpleFamily S) (i : S) (x : Node) :=
  expMap hs (index hs i) (startVector x)

def jacMap (hs : SimpleFamily S) (i : S) := raw i.val (fanMap hs i)

theorem Geometry.fan_est (h : Geometry hs R) (hm : MetricJets S 5 0) :
    Every 4 (fanMap hs) := by
  have ht : Every 4 (fun i : S => expMap hs (index hs i)) :=
    fun V => hm.exponential (n:=3) hs h.inhabited le_rfl zero_le_one V
  exact ht.comp start_estimate

theorem Geometry.jac_est (h : Geometry hs R) (hm : MetricJets S 5 0) :
    Every 3 (jacMap hs) := raw_estimate hm (h.fan_est hm)

theorem trace_orbit (hs : SimpleFamily S) {X : ChartMap} (h : OrbitLaw i.val y X) :
    X = traceRay y (fanMap hs i) := by
  funext t φ
  obtain ⟨Z,hz,he⟩ := h φ
  let a := index hs i
  have hz' : Helmholtz.Convexity.solution (media hs a) y (direction φ) Z := by
    simpa only [a,in_family] using hz
  have hc := canonical_solution hs a y (direction φ)
  have hm := phase_uniqueness (media_spec hs a).2.1.2.1 hz'.2 hc.2 (hz'.1.trans hc.1.symm)
  change X t φ = expMap hs a (y,t • direction φ)
  rw [scaled,he,hm]

theorem Geometry.trace_jac (h : Geometry hs R) (hm : MetricJets S 5 0)
    (ho : OrbitLaw i.val y p.X) : p.J = traceRay y (jacMap hs i) := by
  rw [Source.J,trace_orbit (i:=i) hs ho]
  exact raw_trace i.val (((h.fan_est hm).contDiff i).differentiable (by norm_num)) y

theorem trace_near {j : Node → ℝ} (hj : Continuous j)
    (hc : 0 < c) (hx : c < traceRay y j u θ) :
    Coincide (traceRay y j) (traceRay y (densityGuard hc j)) u θ := by
  have hd : Continuous direction :=
    continuous_iff_continuousAt.mpr fun t => (direction_tangent t).continuousAt
  have ht : Continuous (Function.uncurry (traceRay y j)) :=
    hj.comp (continuous_fst.prodMk (continuous_const.prodMk (hd.comp continuous_snd)))
  filter_upwards [ht.continuousAt.eventually (Ioi_mem_nhds hx)] with q hq
  exact (guardJ_eq hc (le_of_lt hq)).symm

theorem Geometry.trace_transport (h : Geometry hs R) (hm : MetricJets S 5 0)
    (hc : 0 < c) (hM : Margin S r D c)
    (hy : 1 ≤ ‖y‖) (hY : ‖y‖ < D) (ho : OrbitLaw i.val y p.X)
    (hu : (u,θ) ∈ p.region) :
    let j := densityGuard hc (jacMap hs i)
    p.J u θ = j (rk u y θ) ∧
    principal p.J u θ = principalNode j (rk u y θ) ∧
    secondary p.J r u θ = correctionNode r j (rk u y θ) := by
  let j := densityGuard hc (jacMap hs i)
  have hn (t : ℝ) (ht : t ∈ Icc r u) : Coincide p.J (traceRay y j) t θ := by
    have hh := hM i y p hy hY ho u θ hu t ht
    rw [h.trace_jac (i:=i) (p:=p) hm ho] at hh ⊢
    exact trace_near ((h.jac_est hm).contDiff i).continuous hc hh
  have hr := (p.start _ hu).1.le
  have he := hn u ⟨hr,le_rfl⟩
  have hf : (∫ t in r..u, forcing p.J t θ) = windowIntegral r (flux j) (rk u y θ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hr] at ht
    dsimp only
    rw [(hn t ht).forcing_eq]
    exact congrFun (congrFun (trace_flux (h.jac_est hm) hc i y) t) θ
  refine ⟨he.point,?_,?_⟩
  · rw [Paper.WKB.principal,scaleField,he.leading_eq.point] <;> rfl
  rw [secondary,scaleField,correction,primitive,he.leading_eq.point,hf] <;> rfl

#print axioms Geometry.trace_transport
end Helmholtz.Simple.Upper.Uniform
end
