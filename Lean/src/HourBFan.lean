import HourBPanel

/-! Lemma 5.2, main.tex 1478–1541. The source cutoff is chosen after
the optical fan and before the large-frequency threshold. There is no
assumed residual estimate, transfer formula or WKB field in this input. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data (Medium Plane Forward)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Paper.WKB
open Defect MeasureTheory Set Metric Filter
open scoped Real Topology ContDiff
set_option maxHeartbeats 3100000

variable {S : Set Medium} {s : Survey} {o : Observation} {F : Forward}
    {H : Profile} {a : Settings s} {d : Transport} {m k K : ℝ}

structure FanAtlas (H : Profile) (s : Survey) (o : Observation) (S : Set Medium)
    (a : Settings s) (d : Transport) where
  χ : ContDiffBump (0:Plane)
  p : Medium → ℝ → Beam
  K : ℝ
  C : ℝ
  δ : ℝ
  sizes : PanelSizes s a d χ C δ
  short : o.ρ = 2*d.r
  inside : ∀ n ∈ S, InteriorRays s n (p n)
  circle : ∀ n ∈ S, BoundaryRaysE s o n (p n)
  panel : ∀ n ∈ S, ∀ t, Panel s a d χ H K C δ n (p n t) t

def FanAtlas.threshold (q : FanAtlas H s o S a d) := max q.K (max 1 (q.δ⁻¹)^2)

theorem FanAtlas.large (q : FanAtlas H s o S a d) (hk : q.threshold ≤ k) :
    0 < k ∧ q.K ≤ k ∧ ε k ≤ q.δ := by
  have h₀ := le_of_max_le_right hk
  have hm : (1 : ℝ) ≤ max 1 q.δ⁻¹ := le_max_left _ _
  have h₁ : 0 < k := zero_lt_one.trans_le ((one_le_pow₀ hm).trans h₀)
  have hδ := q.sizes.thick
  have hs := Real.sqrt_le_sqrt h₀
  rw [Real.sqrt_sq (zero_le_one.trans hm)] at hs
  have h₂ := (le_max_right (1 : ℝ) q.δ⁻¹).trans hs
  exact ⟨h₁,le_of_max_le_left hk,by
    simpa only [ε,one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hδ) h₂⟩

theorem FanAtlas.chart (q : FanAtlas H s o S a d)
    (hr : Relations H) (ht : TwoOrders H) :
    ∃ d' : Transport, Nonempty (BeamChart H s o S a d' q.threshold) := by
  obtain ⟨D,hD,hb⟩ := sourceBump_cost s d
  have hχ := receiver q.χ q.sizes.inner q.sizes.outer
  refine ⟨d.changed hD,⟨⟨q.χ,sourceBump s d,q.p,q.sizes.radius.le,q.sizes.disk,
    q.short,hχ,sourceBump_measurable s d,q.inside,q.circle,?_,?_⟩⟩⟩
  · intro n hn k hk t
    obtain ⟨hk',_,he⟩ := q.large hk
    exact (q.panel n hn t).glue q.sizes hb hk' he
  intro n hn k hk t
  obtain ⟨hk',hK,he⟩ := q.large hk
  let w := q.panel n hn t
  exact (w.annulus (hD:=hD) q.sizes hk' hK he).representation hr ht hχ
    (w.glue q.sizes hb hk' he) hk'

def FanData (H : Profile) (S : Set Medium) (m : ℝ) :=
  ∃ (hs : SimpleFamily S) (s : Survey) (o : Observation) (a : Settings s)
    (d : Transport), Nonempty (CylinderAtlas s hs) ∧ StationaryAtlas s S ∧
      GeometricTimes s o S m ∧ Nonempty (FanAtlas H s o S a d) ∧ RayAnalysis s S m

theorem fan_charts (hr : Relations H) (ht : TwoOrders H) (h : FanData H S m) :
    ChartData H S m := by
  obtain ⟨hs,s,o,a,d,hc,hp,hl,⟨q⟩,hR⟩ := h
  obtain ⟨d',h'⟩ := q.chart hr ht
  exact ⟨hs,s,o,a,d',q.threshold,hc,hp,hl,h',hR⟩

theorem fan_survey (c : ClassicalFacts H) (hJ : BesselNormalization H)
    (ht : TwoOrders H) (g : Geometry S) (hf : ForwardProblem S F) (h : FanData H S m) :
    Diff.SurveyData S F m :=
  chart_survey c hJ ht g hf (fan_charts c.relations ht h)

#print axioms FanAtlas.chart
#print axioms fan_charts
#print axioms fan_survey
end Helmholtz.Simple.Upper.Incoming
end
