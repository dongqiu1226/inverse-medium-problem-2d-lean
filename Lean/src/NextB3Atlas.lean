import NextB3Repatch

/-! Join the two constructions without changing the geometric
hypotheses on the apparent inverse. All choices are made on the
original family, in particular before selecting the frequency. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data (Plane Medium Forward)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Interfaces.RayForms (actualFlow actualExit)
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open Helmholtz.HourD (ClassicalFacts BesselNormalization)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Paper.WKB (TwoOrders)
open Defect Defect.Cone
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 2300000

variable {s : Survey} {g : Layout s} {S : Set Medium} {hs : SimpleFamily S}
  {o : Observation} {l : ℕ} {β τ : ℝ} {H : Profile} {F : Forward}

structure OpticalLaws (H : Profile) : Prop where
  fresnel : FiniteMorse.RealArc.FresnelLimit
  symbols : Shell.HankelSymbol H
  disk : DiskFacts

structure WaveGeometry (g : Layout s) (hs : SimpleFamily S) where
  R : ℝ
  H : ℝ
  m : ℝ
  W : ℝ
  A : ℝ
  c : ℝ
  C : ℝ
  bound : 0 ≤ A
  growth : 0 < C
  phase : Adaptive.Family s hs R H m W
  optics : ∀ n ∈ S, Nonempty (Recorded g n A c C)
  edges : ∀ n ∈ S, (s.model n).Regular s.D s.A
  measurable : ∀ n ∈ S, ∀ e, Measurable (fun q => s.endpoint n q e)
  periodic : ∀ n ∈ S, ∀ x ∈ ball (0:Plane) s.D,
    Function.Periodic (s.correct n x) (arclength s.b) ∧
    Function.Periodic (s.cosine n x) (arclength s.b)
  order : ∀ n ∈ S, Oriented (s.model n) n s.b (actualFlow s.b)
    (actualExit s.b) (s.entry n) (s.center n)

theorem WaveGeometry.atlas (h : WaveGeometry g hs) (laws : OpticalLaws H) (hr : Relations H)
    (cy : CylinderAtlas s hs) (times : GeometricTimes s o S ((l:ℝ)+β))
    (inv : InverseAtlasE s S l) : OpticalAtlas H S l β := by
  obtain ⟨δ,hδ,hp⟩ := h.phase.stationary cy laws.fresnel h.edges h.measurable h.periodic h.order
  let s' := s.withPatch δ hδ
  let g' : Layout s' := g.repatch hδ
  have hcy := cy.repatch hδ
  have hall (n : Medium) (hn : n ∈ S) : Nonempty (Recorded g' n h.A h.c h.C) := by
    obtain ⟨p⟩ := h.optics n hn
    exact ⟨p.repatch hδ⟩
  have hj (n : Medium) (hn : n ∈ S) : Measurable (Function.uncurry (s'.j n)) := by
    obtain ⟨_,p⟩ := hcy.entry hn
    exact p.measurable
  have hb (n : Medium) (hn : n ∈ S) : Measurable (Function.uncurry (s'.correct n)) :=
    (h.edges n hn).2.2.2.1
  obtain ⟨a,d,hq⟩ := Cone.measured g' hr laws.symbols laws.disk h.bound h.growth hall hj hb
  exact ⟨hs,s',o,a,d,⟨hcy⟩,hp,times.repatch hδ,hq,inv.repatch hδ⟩

theorem WaveGeometry.survey (h : WaveGeometry g hs) (laws : OpticalLaws H)
    (cy : CylinderAtlas s hs) (times : GeometricTimes s o S ((l:ℝ)+β))
    (inv : InverseAtlasE s S l) (c : ClassicalFacts H) (hJ : BesselNormalization H)
    (h₂ : TwoOrders H) (hG : Helmholtz.HourD.Geometry S) (hf : ForwardProblem S F)
    (hr : S ⊆ Diff.regular l β τ) (hβ : 0 < β) (ht : β ≤ 1) (he : 0 ≤ τ) :
    Diff.SurveyData S F ((l:ℝ)+β) :=
  (h.atlas laws c.relations cy times inv).survey c hJ h₂ hG hf hr hβ ht he

#print axioms WaveGeometry.atlas
#print axioms WaveGeometry.survey
end Helmholtz.Simple.Upper.Incoming
end
