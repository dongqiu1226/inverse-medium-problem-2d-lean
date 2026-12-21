import NativeCombined
import B8Normalization
import NextA2Optics

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open MeasureTheory Set Metric
open Helmholtz.Data
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.HourD (ClassicalFacts BesselNormalization)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Simple.Upper.Uniform (valid_stationary layout lemma_5_6 lemma_5_7)
open Helmholtz.Simple.FiniteMorse.RealArc.GaussianB8 (fresnel_limit)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Nontrapping.ShellGain.Arc.Flat (MultiplicativeTrace disk_facts)
open Helmholtz.Main.HankelJets (two_orders)
open Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano (linearPeano)
open scoped Real ContDiff
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {H : Radial.Profile}
    {γ A β ε : ℝ} {l : ℕ}

open Helmholtz.Simple.Upper.Uniform (RealCoefficients ActualRemainder)
open Helmholtz.Optimality.AngularParity.Disk.Wide (PhysicalSynthesis)
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.HourD (CoreOptics geometry_simple)
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
/-- Fix the same instrument before choosing a realization of the far field. -/
theorem survey_with_remainders (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) (hj : JacobiSignFormula) (hw : PolarJacobiFormula)
    (hl : SantaloIdentity) (hn : NormalVariationFormula)
    (c : ClassicalFacts H) (surface : SurfaceTheorem) (tube : SignedCollar) (comp : SmoothComposition)
    (a : ∃ F, HankelProfile 1 (H 0) F) (trace : MultiplicativeTrace)
    (hr : S ⊆ Diff.regular l β ε) (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    RealCoefficients d ∧ ∃ (s : Survey) (o : Observation) (C B : ℝ), o.green = chosenGreenE c (Helmholtz.Main.HankelJets.two_orders c.relations c.hankel (Classical.choose_spec a)) ∧
      0 < C ∧ 0 < B ∧
      (∀ n ∈ S, ∀ k : ℝ, 1 ≤ k → ActualRemainder d o C B n k) ∧
      (∀ n ∈ S, ∀ m ∈ S,
        2*π*(∫ x in ball (0:Plane) (reference d).b, (Real.sqrt (n.n x)-Real.sqrt (m.n x))^2) ≤
        PhaseLift.energy (period (reference d).b) (PhaseLift.tangent (timeGap (reference d) n m))) ∧
      ∀ G : Forward, ForwardProblem S G →
        GeometricSurvey d s o G ((l:ℝ)+β) ∧ NativeClippingAt (reference d) S G ((l:ℝ)+β) := by
  let optics : CoreOptics := ⟨linearPeano,surface,tube,comp⟩
  have hg := geometry_simple optics.expand hs
  have hj₀ := Helmholtz.Instability.P1HS.Cone.Source.BesselFlux.normalization c
  obtain ⟨h,o,C,B,ho,hC,hB,hrm,hrig,hpair⟩ := native_five_one_to_four d hne hf
    linearPeano hj hw hl hn (disk_facts c.poisson trace) c hj₀
    (Helmholtz.Main.HankelJets.two_orders c.relations c.hankel (Classical.choose_spec a)) hg hr hb hu hm
  obtain ⟨u,M,δ,h₁,hδ,hv⟩ := valid_stationary d hne hf linearPeano hj hn hw hl fresnel_limit
  let s := (instrument γ u M d.pos h₁).withPatch δ hδ
  have hT := lemma_5_5_at_collar linearPeano hj hw hl d hne
  refine ⟨h,s,o,C,B,ho,hC,hB,hrm,hrig,?_⟩
  intro G hG
  obtain ⟨hphys,hclip⟩ := hpair G hG
  refine ⟨?_,hclip⟩
  have hq : CommonCircle d o G := by
    refine ⟨(reference d).hd.trans (reference d).hb,mul_pos (by norm_num) (layout d).small,
      hphys,h,C,B,hC,hB,?_⟩
    intro n hmem
    exact ⟨d.short_twice n,hrm n hmem,hrig n hmem⟩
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
    lens := d.common_lens (s:=s) hne hj rfl rfl
    common := hq
    synthesis := hphys
    clipping := hclip
    transform := hT
    valid := hv
    arcs := lemma_5_6 hv
    tests := lemma_5_7 hv }

#print axioms survey_with_remainders
end Helmholtz.Simple.Upper.Incoming.Boundary
end

