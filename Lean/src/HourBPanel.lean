import HourBBumps

/-! Glue the polar coefficients to the exact free wave. The transition
band lies in the flat cone. The same local charts on the annulus
determine the exterior straight leg used by the nonstationary proof. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Radial (Profile)
open Helmholtz.Paper.WKB
open MeasureTheory Set Filter Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 2500000

variable {s : Survey} {a : Settings s} {d : Transport} {p : Beam} {n : Medium}
    {χ : ContDiffBump (0:Plane)} {H : Profile} {K C δ k t D : ℝ} {hD : 0 ≤ D}

def Transport.changed (d : Transport) (hD : 0 ≤ D) : Transport := {d with D := D,hd := hD}

structure Panel (s : Survey) (a : Settings s) (d : Transport)
    (χ : ContDiffBump (0:Plane)) (H : Profile) (K C δ : ℝ)
    (n : Medium) (p : Beam) (t : ℝ) where
  X : ChartMap
  T : ℝ
  r : ℝ
  start : r < d.r
  cone : ∀ x, r < ‖x-pole s t‖ → 1+‖x-pole s t‖ < s.b →
    ∃ θ, X ‖x-pole s t‖ θ = x ∧
      PolarBeam p n (pole s t) X T r ‖x-pole s t‖ θ
  extension : ∀ x, d.r ≤ ‖x-pole s t‖ → LocalC p.φ x ∧ LocalC p.a x
  charts : ∀ x, (‖x‖ ≤ χ.rOut ∨ x ∈ a.d.region) → d.r ≤ ‖x-pole s t‖ →
    JetTube p n (pole s t) X T r C δ x
  principal : jetBound p.Y a.d.region 3 a.d.B (asComplex p.a)
  reciprocal : ∀ x, ‖x‖ ≤ a.L →
    jetBound p.Y a.d.region 2 a.d.A (asComplex (invSpeed p x))
  divergence : ∀ x, ‖x‖ ≤ a.L →
    jetBound p.Y a.d.region 2 a.d.A (drift p.Y (invSpeed p x))
  kernel : ∀ k, K ≤ k → ∀ x, ‖x‖ ≤ a.L →
    jetBound p.Y a.d.region 3 a.d.D (shellFactor χ H k x)

structure PanelSizes (s : Survey) (a : Settings s) (d : Transport)
    (χ : ContDiffBump (0:Plane)) (C δ : ℝ) : Prop where
  radius : 1+2*d.r < s.b
  disk : s.b < a.L
  inner : a.L ≤ χ.rIn
  outer : χ.rOut ≤ 7
  shell : ∀ z : Plane, χ.rIn ≤ ‖z‖ → ‖z‖ ≤ χ.rOut → z ∈ a.d.region
  clear : ∀ z ∈ a.d.region, max a.L (s.b+2*d.r) < ‖z‖
  thick : 0 < δ
  jets : 0 ≤ C
  transport : C+C*C ≤ d.M
  coefficient : amplitudeCap d.w d.M ≤ a.d.B

theorem PanelSizes.distance (h : PanelSizes s a d χ C δ)
    (t : ℝ) {z : Plane} (hz : z ∈ a.d.region) : 2*d.r < ‖z-pole s t‖ := by
  have hh := norm_add_le (z-pole s t) (pole s t)
  rw [sub_add_cancel,pole_norm] at hh
  linarith [(lt_of_le_of_lt (le_max_right _ _) (h.clear z hz))]

theorem Panel.flat_match (q : Panel s a d χ H K C δ n p t) (h : PanelSizes s a d χ C δ)
    (x : Plane) (hx : d.r ≤ ‖x-pole s t‖) (hy : ‖x-pole s t‖ ≤ 2*d.r) :
    flatMatch p.φ p.a p.b x (pole s t) := by
  have hc : Continuous (fun z : Plane ↦ ‖z-pole s t‖) :=
    (continuous_id.sub continuous_const).norm
  have hh : 1+‖x-pole s t‖ < s.b := by linarith [h.radius]
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (q.start.trans_le hx),
    (isOpen_lt (continuous_const.add hc) continuous_const).mem_nhds hh] with z hz hz'
  obtain ⟨θ,he,hp⟩ := q.cone z hz hz'
  have hr : RealizedAt n.n p.φ p.a p.b q.X q.r z ‖z-pole s t‖ θ :=
    ⟨he,by simpa only [polarValue,OpticalWKB.flat,he] using hp.travel.point,
      by simpa only [polarValue,he] using hp.first.point,
      by simpa only [polarValue,he] using hp.second.point⟩
  exact hp.fan.free_equality n.exterior hp.start.1 ⟨hp.start.2,hp.endTime⟩
    (by rw [pole_norm]; exact hz') hr

def SourceCost (s : Survey) (d : Transport) (D : ℝ) :=
  ∀ t x, ‖x-pole s t‖ ≤ 2*d.r → |laplace (sourceBump s d t) x| ≤ D ∧
    ∀ i, |dirOne (sourceBump s d t) x i| ≤ D

theorem Panel.glue (q : Panel s a d χ H K C δ n p t) (h : PanelSizes s a d χ C δ)
    (hcost : SourceCost s d D) (hk : 0 < k) (he : ε k ≤ δ) :
    Gluing (d.changed hD) p n χ (sourceBump s d t) k (pole s t) := by
  refine ⟨sourceBump_smooth s d t,fun _ hx ↦ sourceBump_inner hx,
    fun _ hx ↦ sourceBump_outer hx,?_,q.extension,?_⟩
  · intro x hx hy
    exact ⟨q.flat_match h x hx hy,sourceBump_bound s d t x,hcost t x hy⟩
  intro x hx hy
  have hx' : ‖x‖ ≤ χ.rOut := by
    by_contra! hh
    exact hx (χ.zero_of_le_dist (by rw [dist_zero_right]; exact hh.le))
  exact (q.charts x (.inl hx') hy).prepared (d:=d.changed hD) h.jets h.transport hk he

theorem Panel.annulus (q : Panel s a d χ H K C δ n p t) (h : PanelSizes s a d χ C δ)
    (hk : 0 < k) (hK : K ≤ k) (he : ε k ≤ δ) :
    Annulus a (d.changed hD) p χ H k t := by
  have ht (z : Plane) (hz : z ∈ a.d.region) :
      JetTube p n (pole s t) q.X q.T q.r C δ z :=
    q.charts z (.inr hz) ((by linarith [d.hr] : d.r ≤ 2*d.r).trans (h.distance t hz).le)
  have hj (z : Plane) (hz : z ∈ a.d.region) := ht z hz z (mem_closedBall_self h.thick.le)
  have ho (z : Plane) (hz : z ∈ a.d.region) : a.L < ‖z‖ :=
    (le_max_left _ _).trans_lt (h.clear z hz)
  exact ⟨fun z hz ↦ h.shell z (active_band χ hz).1 (active_band χ hz).2,ho,
    fun _ hz ↦ h.distance t hz,fun z hz ↦ (hj z hz).outer a.hL
      ((pole_norm s t).le.trans h.disk.le) (ho z hz),
    fun z hz ↦ (hj z hz).velocity,q.principal,
    fun z hz ↦ (ht z hz).transport_data (d:=d) h.jets h.transport hk he,
    h.coefficient,q.reciprocal,q.divergence,q.kernel k hK⟩

#print axioms Panel.flat_match
#print axioms Panel.glue
#print axioms Panel.annulus
end Helmholtz.Simple.Upper.Defect
end
