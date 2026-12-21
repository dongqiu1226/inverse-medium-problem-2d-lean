import HourENormal
import HourBFan

/-! Physical version of the single-frequency recovery input. No
truncated inverse, measured data inequality, price, or cutoff operator
is part of a chart. The annular argument fixes the two kernels before
any medium is selected. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data
open Helmholtz.Interfaces (SimpleFamily incomingMeasure)
open Helmholtz.Interfaces.RayForms (actualExit)
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.Diff (regular)
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Paper.WKB
open MeasureTheory Set Filter Metric
open scoped Real
set_option maxHeartbeats 2600000

variable {s : Survey} {S : Set Medium} {a : Medium} {C B δ ε β : ℝ} {l : ℕ}
  {H : Profile} {F : Forward}

theorem BoundsE.grow (h : BoundsE l B) (hB : B ≤ C) : BoundsE l C := by
  refine ⟨h.positive.trans_le hB,?_,?_⟩
  · intro R hr z
    have hp := zero_lt_one.trans_le hr
    exact (h.k _ hr _).trans (mul_le_mul_of_nonneg_right hB (by unfold kernelEnvelope; positivity))
  intro R hr z j
  exact (h.lrow _ hr _ _).trans (mul_le_mul_of_nonneg_right hB (by unfold rieszMajorE; positivity))

structure WeightE (s : Survey) (C : ℝ) where
  W : Plane → ℝ
  cont : Continuous W
  supp : tsupport W ⊆ ball (0:Plane) s.D
  size : ∀ x, |W x| ≤ C

def WeightE.probe (p : WeightE s C) (h : BoundsE l C) : MultiplierProbe s.D C :=
  ⟨kernelE l,p.W,fun _ hr => kernelE_cont l hr,p.cont,p.supp,h.k,p.size⟩

structure AngularJetsE (s : Survey) (a : Medium) (C : ℝ) where
  coeff : EndsE → ℝ → Fin 2 → PartE → ℝ
  rays : ∀ᵐ q ∂incomingMeasure s.b, ChordE (rayE s a q) (actualExit s.b a q) C
  bound : ∀ᵐ q ∂incomingMeasure s.b, ∀ t ∈ Ioc 0 (actualExit s.b a q), ∀ j i,
    |coeff q t j i| ≤ C

def AngularJetsE.rows (r : AngularJetsE s a C) (h : BoundsE l C) : RieszRowsE s a C :=
  ⟨rieszE l,r.coeff,r.rays,h.lrow,r.bound⟩

structure InverseChartE (s : Survey) (S : Set Medium) (a : Medium) (C δ : ℝ)
    (h : BoundsE l C) where
  e : EndpointE s C
  W : WeightE s C
  jets : AngularJetsE s a C
  motion : FamilyE s S a C C δ e
  disk : DiskChangeE s a
  back : BackprojectionE s a C e (W.probe h)
  normal : NormalRegularityE s a S C W.W
  derivatives : ∀ w, firstRegular w → periodic2 w (period s.b) →
    Nonempty (DifferentiatedE back w (jets.rows h))

def InverseChartE.rows {h : BoundsE l C} (p : InverseChartE s S a C δ h)
    (hs : s.Valid S) (ha : a ∈ S) : RayRowsE s S a l C δ where
  e := p.e
  path := p.motion
  q := p.back.filter
  k := p.W.probe h
  r := p.jets.rows h
  high w hw ht := (Classical.choice (p.derivatives w hw ht)).high h.positive
  split _ hb := p.back.split hs ha h.positive p.disk p.normal hb
  convolution b _ R hr x :=
    p.back.probe p.disk hs ha b (modulusE_band l hr).integrable (fun _ => rfl) x
  derivative R hr x w hw ht :=
    (Classical.choice (p.derivatives w hw ht)).riesz (l:=l) hr x rfl

def InverseAtlasE (s : Survey) (S : Set Medium) (l : ℕ) :=
  ∀ B : ℝ, ∀ h : BoundsE l B, ∃ C δ : ℝ, ∃ hB : B ≤ C, 0 < δ ∧
    ∀ a ∈ S, Nonempty (InverseChartE s S a C δ (h.grow hB))

theorem InverseAtlasE.analysis (h : InverseAtlasE s S l) (hs : s.Valid S)
    (hr : S ⊆ regular l β ε) (hβ : 0 < β) (ht : β ≤ 1) (he : 0 ≤ ε) :
    RayAnalysis s S ((l:ℝ)+β) := by
  obtain ⟨B,hb⟩ := boundsE l
  obtain ⟨C,δ,hC,hd,hp⟩ := h B hb
  refine rayAnalysisE hs hr hβ ht he ⟨C,δ,hb.positive.trans_le hC,hd,?_⟩
  intro a ha
  exact ⟨(Classical.choice (hp a ha)).rows hs ha⟩

namespace Incoming
open Defect

def GeometricAtlasE (H : Profile) (S : Set Medium) (l : ℕ) (β : ℝ) :=
  ∃ (hs : SimpleFamily S) (s : Survey) (o : Observation) (v : Settings s)
    (d : Transport), Nonempty (CylinderAtlas s hs) ∧ StationaryAtlas s S ∧
      GeometricTimes s o S ((l:ℝ)+β) ∧ Nonempty (FanAtlas H s o S v d) ∧ InverseAtlasE s S l

theorem GeometricAtlasE.fan (h : GeometricAtlasE H S l β)
    (hr : S ⊆ regular l β ε) (hβ : 0 < β) (ht : β ≤ 1) (he : 0 ≤ ε) :
    FanData H S ((l:ℝ)+β) := by
  obtain ⟨hs,s,o,v,d,⟨hc⟩,hp,hl,q,i⟩ := h
  exact ⟨hs,s,o,v,d,⟨hc⟩,hp,hl,q,i.analysis (hp.valid hc) hr hβ ht he⟩

theorem GeometricAtlasE.optics (h : GeometricAtlasE H S l β) (c : ClassicalFacts H)
    (h₂ : TwoOrders H) (g : Geometry S) (hr : S ⊆ regular l β ε)
    (hβ : 0 < β) (ht : β ≤ 1) (he : 0 ≤ ε) :
    OpticalConstruction H S ((l:ℝ)+β) :=
  beam_optics c h₂ g (charts_to_beams g (fan_charts c.relations h₂ (h.fan hr hβ ht he)))

theorem GeometricAtlasE.survey (h : GeometricAtlasE H S l β) (c : ClassicalFacts H)
    (hJ : BesselNormalization H) (h₂ : TwoOrders H) (g : Geometry S)
    (hf : ForwardProblem S F) (hr : S ⊆ regular l β ε)
    (hβ : 0 < β) (ht : β ≤ 1) (he : 0 ≤ ε) :
    Diff.SurveyData S F ((l:ℝ)+β) :=
  fan_survey c hJ h₂ g hf (h.fan hr hβ ht he)

#print axioms GeometricAtlasE.optics
#print axioms GeometricAtlasE.survey
end Incoming
end Helmholtz.Simple.Upper
end
