import NextB3Heading
import NextB3Measured

/-! Survey.δ is the width of the stationary-phase patches. Derive it
after selecting the geometric family, and check that all unrelated
objects are preserved, including the differentiated inverse chart. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data (Plane Medium)
open Helmholtz.Interfaces (SimpleFamily)
open Defect Defect.Cone Incoming
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 2600000

variable {S : Set Medium} {hs : SimpleFamily S} {s : Survey} {o : Observation}
  {A B C δ ε m c : ℝ} {a : Medium} {l : ℕ}

def EndpointE.repatch (e : EndpointE s A) (hδ : 0 < δ) :
    EndpointE (s.withPatch δ hδ) A :=
  ⟨e.pt,e.jac,e.pt_meas,e.jac_meas,e.range,e.size,e.law⟩

theorem FamilyE.repatch {e : EndpointE s A} (f : FamilyE s S a A C ε e)
    (hδ : 0 < δ) : FamilyE (s.withPatch δ hδ) S a A C ε (e.repatch hδ) := by
  refine ⟨f.interp,?_,?_⟩
  · intro b hb h
    obtain ⟨p⟩ := f.close b hb h
    exact ⟨⟨p.W,p.J,p.row,p.start,p.finish,p.regularW,p.regularJ,p.periodic,p.actual,
      p.variation,p.continuous,p.density,p.drift⟩⟩
  intro b hb h
  obtain ⟨p⟩ := f.far b hb h
  exact ⟨⟨p.J,p.regular,p.periodic,p.row,p.smooth,p.control⟩⟩

def InverseChartE.repatch {h : BoundsE l C} (p : InverseChartE s S a C ε h)
    (hδ : 0 < δ) : InverseChartE (s.withPatch δ hδ) S a C ε h where
  e := p.e.repatch hδ
  W := ⟨p.W.W,p.W.cont,p.W.supp,p.W.size⟩
  jets := ⟨p.jets.coeff,p.jets.rays,p.jets.bound⟩
  motion := p.motion.repatch hδ
  disk := ⟨p.disk.null,p.disk.through,p.disk.polar⟩
  back := ⟨p.back.spatial,p.back.integrable,p.back.identity,p.back.half⟩
  normal := p.normal
  derivatives := by
    intro w hw hp
    obtain ⟨d⟩ := p.derivatives w hw hp
    exact ⟨⟨d.D,d.first,d.real,d.derivative,d.half,d.change⟩⟩

theorem InverseAtlasE.repatch (h : InverseAtlasE s S l) (hδ : 0 < δ) :
    InverseAtlasE (s.withPatch δ hδ) S l := by
  intro B hb
  obtain ⟨C,ε,hB,he,hh⟩ := h B hb
  refine ⟨C,ε,hB,he,?_⟩
  intro n hn
  obtain ⟨p⟩ := hh n hn
  exact ⟨p.repatch hδ⟩

def Incoming.CylinderAtlas.repatch (p : CylinderAtlas s hs) (hδ : 0 < δ) :
    CylinderAtlas (s.withPatch δ hδ) hs where
  simple := p.simple
  R := p.R
  lower := p.lower
  upper := p.upper
  radius := p.radius
  positive := p.positive
  coefficients := p.coefficients
  disk := p.disk
  variableArea := p.variableArea
  record := fun a => ⟨(p.record a).area,(p.record a).center,(p.record a).rows,
    (p.record a).measurable,(p.record a).symmetric,(p.record a).identity⟩
  E := p.E
  X := p.X
  T := p.T
  charts := p.charts
  endpoint := p.endpoint

theorem Incoming.GeometricTimes.repatch (p : GeometricTimes s o S m) (hδ : 0 < δ) :
    GeometricTimes (s.withPatch δ hδ) o S m :=
  ⟨p.exponent,fun n hn => ⟨(p.time n hn).regular,(p.time n hn).top,(p.time n hn).exit⟩⟩

def Defect.Cone.Layout.repatch (g : Layout s) (hδ : 0 < δ) : Layout (s.withPatch δ hδ) :=
  ⟨g.χ,g.r,g.l,g.L,g.U,g.V,g.Z,g.R,g.small,g.patch,g.trace,g.interior,g.clearance,
    g.separated,g.cutoff,g.expanded,g.room,g.collar,g.chart,g.finite⟩

def Defect.Cone.Recorded.repatch {g : Layout s} (p : Recorded g a A c C) (hδ : 0 < δ) :
    Recorded (g.repatch hδ) a A c C :=
  ⟨p.fan,p.geometry,p.smooth,p.rays,p.curvature,p.density,p.selected,p.bound,p.correct⟩

#print axioms InverseAtlasE.repatch
#print axioms Incoming.CylinderAtlas.repatch
#print axioms Defect.Cone.Recorded.repatch
end Helmholtz.Simple.Upper
end
