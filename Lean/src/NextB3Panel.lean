import NextB3Layout

/-! Simultaneous parameter selection. The panel constants are chosen
once for the full family, before the medium, source or frequency. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Helmholtz.Data (Plane Medium)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB
open MeasureTheory Filter Set Metric Shell
open scoped Real ContDiff Topology
set_option maxHeartbeats 1800000

variable {s : Survey} {g : Layout s} {H : Profile} {A t : ℝ} {n : Medium}

structure Limits (g : Layout s) (H : Profile) (A : ℝ) where
  d : Transport
  a : Settings s
  K : ℝ
  Apos : 0 ≤ A
  start : d.r = 2*g.r
  region : a.d.region = annulus g.U g.V
  sizes : PanelSizes s a d g.χ (4*A) (g.r/2)
  lead : ∀ p : Beam, Base p g.L g.U g.V A →
    jetBound p.Y a.d.region 3 a.d.B (asComplex p.a)
  field : ∀ p : Beam, Base p g.L g.U g.V A → ∀ x, ‖x‖ ≤ a.L →
    jetBound p.Y a.d.region 2 a.d.A (asComplex (invSpeed p x)) ∧
    jetBound p.Y a.d.region 2 a.d.A (drift p.Y (invSpeed p x))
  kernel : ∀ p : Beam, Base p g.L g.U g.V A → ∀ k, K ≤ k → ∀ x, ‖x‖ ≤ a.L →
    jetBound p.Y a.d.region 3 a.d.D (shellFactor g.χ H k x)

theorem limits_exist (g : Layout s) (hA : 0 ≤ A) (hr : Relations H)
    (hs : HankelSymbol H) (hd : DiskFacts) : Nonempty (Limits g H A) := by
  obtain ⟨d,hdr,hdm⟩ := g.transport A hA
  have hb := s.hd.trans s.hb
  have hL := zero_le_one.trans g.large.le
  obtain ⟨P,Q,hP,hQ,ht,hi⟩ := hd _ _ _ hb g.trace g.interior
  obtain ⟨E,hE,he⟩ := normalized_bounds hL g.clearance g.V hA
  obtain ⟨K,D,_,hD,hk⟩ := shell_bounds hr hs g.clearance g.V
    (χ:=(g.χ:ScalarField)) g.χ.contDiff hA
  let B := max (flowCost A 3 A) (amplitudeCap d.w d.M)
  have hB : 0 ≤ B := (flow_cost_nn hA A 3).trans (le_max_left _ _)
  let o : Outer := ⟨annulus g.U g.V,annulus_open _ _,annulus_finite _ _,E,B,D,hE,hB,hD⟩
  let a : Settings s := ⟨g.L,g.l,Q,P,0,0,o,zero_lt_one.trans (hb.trans g.trace),g.interior,
    g.large.le,(g.order.trans g.upper).le,hQ,hP,le_rfl,le_rfl,hi,ht⟩
  have hsize : PanelSizes s a d g.χ (4*A) (g.r/2) := by
    refine ⟨by rw [hdr]; linarith [g.patch],g.trace.trans g.interior,
      (g.clearance.trans g.cutoff).le,(g.expanded.trans g.upper).le,?_,?_,
      half_pos g.small,by positivity,by rw [hdm],le_max_right _ _⟩
    · exact fun z hu hv => ⟨g.cutoff.trans_le hu,hv.trans_lt g.expanded⟩
    intro z hz
    change z ∈ annulus g.U g.V at hz
    rw [hdr]
    exact max_lt (g.clearance.trans hz.1) (by linarith [g.separated,hz.1])
  exact ⟨⟨d,a,K,hA,hdr,rfl,hsize,
    fun p hp => (hp.principal hA).increase (le_max_left _ _),
    he,fun p hp => hk p.Y hp.velocity⟩⟩

def Limits.panel (l : Limits g H A) {p : Source n (pole s t) g.r g.R}
    (h : RawBounds p g.Z A) :
    Panel s l.a l.d g.χ H l.K (4*A) (g.r/2) n (p.beam (g.crop t)) t where
  X := p.X
  T := p.T
  r := g.r
  start := by rw [l.start]; linarith [g.small]
  cone := fun z hz hh => p.flat_cone (g.crop t) hz (by rw [pole_norm]; exact hh)
  extension := fun z hz => p.extension (g.crop t)
    ((by rw [l.start]; linarith [g.small] : g.r < l.d.r).trans_le hz)
  charts := by
    intro x hx hd z hz
    rw [l.region] at hx
    rw [l.start] at hd
    exact h.point (g.crop t) l.Apos (g.tube hx hd hz)
  principal := l.lead _ (g.base h)
  reciprocal := fun x hx => (l.field _ (g.base h) _ hx).1
  divergence := fun x hx => (l.field _ (g.base h) _ hx).2
  kernel := l.kernel _ (g.base h)

#print axioms limits_exist
#print axioms Limits.panel
end Helmholtz.Simple.Upper.Defect.Cone
end
