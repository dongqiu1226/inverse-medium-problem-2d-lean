import HourBIdentity
import HourECharts

/-! Choose both boundary-amplitude constants and the cutoff width from
the optical panel. The original observation enters only through the order
and the two regularized-time bounds. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data (Medium Plane Forward)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Radial (Profile)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Paper.WKB
open Defect MeasureTheory Set Metric Filter
open scoped Real Topology ContDiff
set_option maxHeartbeats 2400000

variable {S : Set Medium} {s : Survey} {o : Observation} {F : Forward}
    {H : Profile} {a : Settings s} {d : Transport} {m β τ : ℝ} {l : ℕ}

structure MeasuredAtlas (H : Profile) (s : Survey) (S : Set Medium)
    (a : Settings s) (d : Transport) where
  χ : ContDiffBump (0:Plane)
  p : Medium → ℝ → Beam
  K : ℝ
  C : ℝ
  δ : ℝ
  J : ℝ
  hJ : 0 < J
  sizes : PanelSizes s a d χ C δ
  panel : ∀ n ∈ S, ∀ t, Panel s a d χ H K C δ n (p n t) t
  common : ∀ n, ∀ hn : n ∈ S, MatchedRays (p:=p n) (panel n hn) J

def MeasuredAtlas.observation (q : MeasuredAtlas H s S a d) (o : Observation) : Observation :=
  {o with
    c := (Real.sqrt (8*π*q.J))⁻¹
    hc := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) q.hJ))
    B := q.C
    ρ := 2*d.r
    hρ := mul_pos (by norm_num) d.hr}

def MeasuredAtlas.atlas (q : MeasuredAtlas H s S a d) (o : Observation) :
    FanAtlas H s (q.observation o) S a d where
  χ := q.χ
  p := q.p
  K := q.K
  C := q.C
  δ := q.δ
  sizes := q.sizes
  short := rfl
  inside := fun n hn ↦ (q.common n hn).interior q.sizes
  circle := fun n hn ↦ (q.common n hn).boundary q.sizes rfl le_rfl le_rfl
  panel := q.panel

theorem MeasuredAtlas.times (q : MeasuredAtlas H s S a d)
    (h : GeometricTimes s o S m) : GeometricTimes s (q.observation o) S m := by
  refine ⟨h.exponent,?_⟩
  intro n hn
  have hi := h.time n hn
  exact ⟨hi.regular,hi.top,hi.exit⟩

/-- Remaining geometric input for the conditional Section 5 reduction.

* `CylinderAtlas` describes the compactified ray family and its phase-space
  change of variables. The same Liouville measure gives both Santaló laws.
* `StationaryAtlas` supplies the local stationary phase charts and the signs
  and orientations on their overlap with the physical family.
* `GeometricTimes` concerns individual travel times after subtraction of
  the free chord. `SingleTime.of_calibration` also accepts smooth calibrations.
* `MeasuredAtlas` contains a common polar fan, its Jacobi ODE and finite
  derivative bounds on the enlarged charts. The error field, the scaled
  trace and the two measurement estimates are constructed downstream.
* `InverseAtlasE` describes the ray-space inverse and the normal operator.

The existence of these simultaneous charts for all media in a given
family is a separate obligation. The data are explicit arguments. -/
def OpticalAtlas (H : Profile) (S : Set Medium) (l : ℕ) (β : ℝ) :=
  ∃ (hs : SimpleFamily S) (s : Survey) (o : Observation) (v : Settings s)
    (d : Transport), Nonempty (CylinderAtlas s hs) ∧ StationaryAtlas s S ∧
      GeometricTimes s o S ((l:ℝ)+β) ∧ Nonempty (MeasuredAtlas H s S v d) ∧ InverseAtlasE s S l

theorem OpticalAtlas.geometry (h : OpticalAtlas H S l β) : GeometricAtlasE H S l β := by
  obtain ⟨hs,s,o,v,d,hc,hp,hl,⟨q⟩,hi⟩ := h
  exact ⟨hs,s,q.observation o,v,d,hc,hp,q.times hl,⟨q.atlas o⟩,hi⟩

theorem OpticalAtlas.survey (h : OpticalAtlas H S l β) (c : ClassicalFacts H)
    (hJ : BesselNormalization H) (h₂ : TwoOrders H) (g : Geometry S)
    (hf : ForwardProblem S F) (hr : S ⊆ Diff.regular l β τ)
    (hβ : 0 < β) (ht : β ≤ 1) (he : 0 ≤ τ) :
    Diff.SurveyData S F ((l:ℝ)+β) :=
  h.geometry.survey c hJ h₂ g hf hr hβ ht he

#print axioms MeasuredAtlas.atlas
#print axioms OpticalAtlas.survey
end Helmholtz.Simple.Upper.Incoming
end
