import NextB3JetPoint
import NextB1Radius
import SmoothApprox

/-! Fix the nested radii on the same collar as the ray-space
construction. Keep the support of the artificial extension outside
all convolution balls and all the integration-by-parts annuli. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.WKB
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Concentration.Virial (weight_exists)
open Helmholtz.Simple.Upper.Incoming.Boundary (Collar)
open MeasureTheory Filter Set Metric Shell
open scoped Real ContDiff Topology
set_option maxHeartbeats 1500000

structure Layout (s : Survey) where
  χ : ContDiffBump (0:Plane)
  r : ℝ
  l : ℝ
  L : ℝ
  U : ℝ
  V : ℝ
  Z : ℝ
  R : ℝ
  small : 0 < r
  patch : 1+4*r < s.b
  trace : s.b < l
  interior : l < L
  clearance : L < U
  separated : s.b+4*r < U
  cutoff : U < χ.rIn
  expanded : χ.rOut < V
  room : V+r/2 < Z
  collar : 2*s.b-1 < Z
  chart : Z < R
  finite : R < 7

variable {S : Set Medium} {hs : SimpleFamily S} {s : Survey} {γ t A : ℝ}
  {x z : Plane} {n : Medium}

def standard (h : Helmholtz.Simple.Upper.Incoming.Boundary.Collar hs γ) (hb : s.b = 1+γ) : Layout s where
  χ := h.bump
  r := γ/16
  l := 1+5*γ/4
  L := 1+3*γ/2
  U := 1+7*γ/4
  V := 1+13*γ/4
  Z := 1+15*γ/4
  R := 1+31*γ/8
  small := by linarith [h.pos]
  patch := by linarith [h.pos]
  trace := by linarith [h.pos]
  interior := by linarith [h.pos]
  clearance := by linarith [h.pos]
  separated := by linarith [h.pos]
  cutoff := by change _ < 1+2*γ; linarith [h.pos]
  expanded := by change 1+3*γ < _; linarith [h.pos]
  room := by linarith [h.pos]
  collar := by linarith [h.pos]
  chart := by linarith [h.pos]
  finite := by linarith [h.small]

/-- Interior elliptic regularity and the scaled trace and embedding
used at main.tex 1538–1540. These are ordinary disk estimates for
arbitrary fields; there is no assumption on WKB errors or rays. -/
def DiskFacts : Prop :=
  ∀ b l L : ℝ, 1 < b → b < l → l < L →
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ diskInequalities l b P ∧ diskInterior L l Q

namespace Layout
variable (g : Layout s)

theorem large : 1 < g.L := (s.hd.trans s.hb).trans (g.trace.trans g.interior)

theorem order : g.L < g.V :=
  g.clearance.trans (g.cutoff.trans (g.χ.rIn_lt_rOut.trans g.expanded))

theorem upper : g.V < 7 := by linarith [g.room,g.small,g.chart,g.finite]

def crop (g : Layout s) (t : ℝ) : Crop (pole s t) g.Z g.R :=
  ⟨by rw [pole_norm]; exact g.collar,by linarith [g.large,g.order,g.room,g.small],g.chart⟩

theorem away (hz : z ∈ annulus g.U g.V) (t : ℝ) : 4*g.r < ‖z-pole s t‖ := by
  have hh := norm_add_le (z-pole s t) (pole s t)
  rw [sub_add_cancel,pole_norm] at hh
  linarith [g.separated,hz.1]

theorem in_field (t : ℝ) : annulus g.U g.V ⊆ field (pole s t) g.r g.Z := by
  intro z hz
  exact ⟨by linarith [g.away hz t,g.small],by linarith [hz.2,g.room,g.small]⟩

theorem tube (hx : ‖x‖ ≤ g.χ.rOut ∨ x ∈ annulus g.U g.V)
    (hd : 2*g.r ≤ ‖x-pole s t‖) (hz : z ∈ closedBall x (g.r/2)) :
    z ∈ field (pole s t) g.r g.Z := by
  have h₁ : ‖x‖ < g.V := hx.elim (fun he => he.trans_lt g.expanded) (fun he => he.2)
  have h₂ : ‖z-x‖ ≤ g.r/2 := by rw [← dist_eq_norm]; exact hz
  have h₃ := norm_sub_le (z-pole s t) (z-x)
  rw [show z-pole s t-(z-x) = x-pole s t by abel] at h₃
  have h₄ := norm_add_le (z-x) x
  rw [sub_add_cancel] at h₄
  exact ⟨by linarith [g.small],by linarith [g.room]⟩

theorem base {p : Source n (pole s t) g.r g.R} (hp : RawBounds p g.Z A) :
    Base (p.beam (g.crop t)) g.L g.U g.V A := by
  obtain ⟨hφ,ha,_⟩ := hp.cut (g.crop t)
  refine ⟨hφ.shrink (g.in_field t),ha.shrink (g.in_field t),?_⟩
  intro z hz
  obtain ⟨u,θ,rfl,hb⟩ := p.chart (g.crop t) (g.in_field t hz)
  exact hb.outer g.large.le ((pole_norm _ _).le.trans (g.trace.trans g.interior).le)
    (g.clearance.trans hz.1)

theorem transport (A : ℝ) (hA : 0 ≤ A) :
    ∃ d : Transport, d.r = 2*g.r ∧ d.M = 4*A+(4*A)*(4*A) := by
  obtain ⟨w,hw,hc⟩ := weight_exists (show (0:ℝ) < 1 from zero_lt_one)
  exact ⟨⟨w,4*A+4*A*(4*A),0,2*g.r,by positivity,le_rfl,by linarith [g.small],hw,hc⟩,
    rfl,rfl⟩
end Layout

#print axioms standard
#print axioms Layout.base
#print axioms Layout.transport
end Helmholtz.Simple.Upper.Defect.Cone
end
