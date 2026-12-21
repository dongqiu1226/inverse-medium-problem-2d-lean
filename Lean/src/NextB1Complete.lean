import NextD1Simple
import NextB3Ready

/-! §5. Assemble the data needed by the upper and sharp estimates.
The instrument is a computed function of the collar and the edge and
Jacobi bounds. The remaining estimates do not quantify over an unknown
physical survey, a WKB atlas, or a stationary-phase conclusion. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Upper.Defect.Cone (emitted standard)
open Helmholtz.Simple.Upper.Adaptive (edgeCost)
open scoped Topology Real ContDiff
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 512

/-- The radius and the two survey thresholds do not enter the ray
derivative bounds as unknown parameters. The constant L is the allowed
bound in the eventual survey, absent from all actual edge functions. -/
structure RawGeometry (S : Set Medium) (m : ℝ) where
  hs : SimpleFamily S
  γ : ℝ
  collar : Collar hs γ
  jets : @Jets.PolarJets (Param S) (TopologicalSpace.metrizableSpaceMetric _)
    (media hs) (1+3*γ)
  launches : ∀ a, BoundaryLaunchFamily (1+γ) (media hs a)
  edges : ∀ c : ℝ, ∀ hc : 0 < c, ∃ H J B A : ℝ, ∀ L : ℝ,
    OpticalJets collar (s:=instrument γ c L collar.pos hc) rfl H J B A
  observation : Observation
  exponent : m = order observation.degree observation.β
  regular : ∀ (c L : ℝ) (hc : 0 < c), ∀ n ∈ S,
    PhaseLift.Regular (regularTime (instrument γ c L collar.pos hc) n) observation.M
  holder : ∀ (c L : ℝ) (hc : 0 < c), ∀ n ∈ S,
    HolderTop (regularTime (instrument γ c L collar.pos hc) n)
      (observation.degree+1) observation.β observation.H
  frames : ∀ (c L : ℝ) (hc : 0 < c), ∃ A B M δ : ℝ, 0 < A ∧ 0 ≤ B ∧ 0 < δ ∧
    ∀ a ∈ S, ∀ d : SmoothDisk a (1+3*γ),
      HalfOrder.Variation.Frame (instrument γ c L collar.pos hc) S a A B M (1+3*γ) δ
        (by change 1+γ < 1+3*γ; linarith [collar.pos]) d

theorem RawGeometry.disk {S : Set Medium} {m : ℝ} {Y : Radial.Profile}
    (g : RawGeometry S m) (hne : S.Nonempty) (fo : OpticalFormulas Y)
    (hv : NormalVariationFormula) : Nonempty (DiskData S m) := by
  have p := g.collar.polar fo.sign g.jets
  obtain ⟨c,C,hc,_,hgeo⟩ := p.choose g.collar.pos hv hne
  obtain ⟨d,U,hd,hU,hu⟩ := p.bounds
  obtain ⟨H,J,B,A,hw⟩ := g.edges c hc
  let L := edgeCost (instrument g.γ c 1 g.collar.pos hc) H J B d
  let s := instrument g.γ c L g.collar.pos hc
  have h : Physical s (1+3*g.γ) := survey_physical g.γ c L 1 g.collar.pos hc
    one_pos (emitted (1+g.γ) g.γ)
  have hcost : edgeCost s H J B d ≤ s.A := le_rfl
  have hf := p.fan fo.polar fo.santalo hne h.toAligned
  obtain ⟨⟨cy⟩,_⟩ := p.atlas hne h.radius h.jacobi hf g.launches
  obtain ⟨waves⟩ := (hw L).wave hne rfl h rfl p
    (fun a => (hgeo L a).1) hd hU hu hcost cy
  exact ⟨⟨g.hs,s,standard g.collar (s:=s) rfl,g.observation,1+3*g.γ,
    h.toAligned,p.simple,g.jets,g.launches,h.times p.simple hne g.observation
      g.exponent (g.regular c L hc) (g.holder c L hc),g.frames c L hc,waves⟩⟩

#print axioms RawGeometry.disk
end Helmholtz.Simple.Upper.Incoming.Boundary
end
