import FinishB1Shared
import FinishB2Xray
import FinishB3Stationary
import FinishB3Hankel

/-! A single instrument for the first seven lemmas in Section 5.
Stationary phase sets the auxiliary patch width. Changing that width
preserves all physical fields, both radii, the directions and the
point-source realization. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open MeasureTheory Set Metric
open Helmholtz.Data
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.HourD (ClassicalFacts CoreOptics BesselNormalization)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Optimality.AngularParity.Disk.Wide (PhysicalSynthesis)
open Helmholtz.Simple.Upper.Uniform (valid_stationary ShortArcs NormalTests lemma_5_6 lemma_5_7)
open scoped Real ContDiff
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {H : Radial.Profile}
    {γ A β ε : ℝ} {l : ℕ} {F : Forward}

def RayEstimate (b : ℝ) (S : Set Medium) :=
  ∃ C : ℝ, 0 < C ∧ ∀ n ∈ S, ∀ v : Contrast, Supported v →
    ∀ f : Plane → ℝ, Measurable f → f =ᵐ[volume] (v : Plane → ℝ) →
    (∀ᵐ q ∂incomingMeasure b, IntegrableOn
      (fun t => f (actualFlow b n q t).1 / n.n (actualFlow b n q t).1)
      (Icc 0 (actualExit b n q))) ∧
    MemLp (rayIntegral n (actualFlow b) (actualExit b) f) 2 (incomingMeasure b) ∧
    negativeHalf v ≤ C * raySize b n f

structure GeometricSurvey (d : Collar hs γ) (s : Survey) (q : Observation)
    (F : Forward) (m : ℝ) : Prop where
  radius : s.b = 1+γ
  interior : s.D = 1+γ/2
  model : s.model = (reference d).model
  jacobi : s.j = (reference d).j
  correction : s.correct = (reference d).correct
  cosine : s.cosine = (reference d).cosine
  endpoint : s.endpoint = (reference d).endpoint
  center : s.center = (reference d).center
  entry : s.entry = (reference d).entry
  lens : CommonLens s S (1+4*γ)
  common : CommonCircle d q F
  synthesis : PhysicalSynthesis s q S F
  clipping : ClippingAt s S F m
  transform : RayEstimate s.b S
  valid : s.Valid S
  arcs : ShortArcs s S
  tests : NormalTests s S

theorem Collar.lemmas_5_1_to_7 (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) (o : CoreOptics) (fo : OpticalFormulas H)
    (hn : NormalVariationFormula) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (h₂ : TwoOrders H) (f : ForwardProblem S F) (hr : S ⊆ Diff.regular l β ε)
    (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    ∃ (s : Survey) (q : Observation),
      GeometricSurvey d s (canonicalObservationE c h₂ q) F ((l:ℝ)+β) := by
  obtain ⟨q,hq,hclip⟩ := d.lemmas_5_1_to_4 hne hf o fo hn c hj h₂ f hr hb hu hm
  obtain ⟨u,M,δ,h₁,hδ,hv⟩ :=
    valid_stationary d hne hf o.peano fo.sign hn fo.polar fo.santalo fo.laws.fresnel
  let s := (instrument γ u M d.pos h₁).withPatch δ hδ
  have hT := lemma_5_5_at_collar o.peano fo.sign fo.polar fo.santalo d hne
  refine ⟨s,q,?_⟩
  exact {
    radius := rfl
    interior := rfl
    model := rfl
    jacobi := rfl
    correction := rfl
    cosine := rfl
    endpoint := rfl
    center := rfl
    entry := rfl
    lens := d.common_lens (s:=s) hne fo.sign rfl rfl
    common := hq
    synthesis := hq.2.2.1
    clipping := hclip
    transform := hT
    valid := hv
    arcs := lemma_5_6 hv
    tests := lemma_5_7 hv }

theorem lemmas_5_1_to_7 (hs : SimpleFamily S) (hne : S.Nonempty)
    (hf : SmoothBound S A) (o : CoreOptics) (fo : OpticalFormulas H)
    (hn : NormalVariationFormula) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (h₂ : TwoOrders H) (f : ForwardProblem S F) (hr : S ⊆ Diff.regular l β ε)
    (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    ∃ (γ : ℝ) (d : Collar hs γ) (s : Survey) (q : Observation),
      GeometricSurvey d s (canonicalObservationE c h₂ q) F ((l:ℝ)+β) := by
  obtain ⟨γ,d⟩ := collar_exists hs hne
  exact ⟨γ,d,d.lemmas_5_1_to_7 hne hf o fo hn c hj h₂ f hr hb hu hm⟩

/-- The scalar two-term expansion suffices. All required derivative
estimates of the outgoing profiles are recovered from their recurrences. -/
theorem lemmas_5_1_to_7_of_sources (hs : SimpleFamily S) (hne : S.Nonempty)
    (hf : SmoothBound S A) (o : CoreOptics) (src : OpticalSources)
    (hn : NormalVariationFormula) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (h₂ : TwoOrders H) (f : ForwardProblem S F) (hr : S ⊆ Diff.regular l β ε)
    (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    ∃ (γ : ℝ) (d : Collar hs γ) (s : Survey) (q : Observation),
      GeometricSurvey d s (canonicalObservationE c h₂ q) F ((l:ℝ)+β) :=
  lemmas_5_1_to_7 hs hne hf o (src.formulas c h₂) hn c hj h₂ f hr hb hu hm

#print axioms Collar.lemmas_5_1_to_7
#print axioms lemmas_5_1_to_7
#print axioms lemmas_5_1_to_7_of_sources
end Helmholtz.Simple.Upper.Incoming.Boundary
end
