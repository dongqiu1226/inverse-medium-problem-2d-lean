import IndependentB10
import ContrastB10
import MovingBandsB10
import GreenB10
import SamplesB10
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Simple.Upper.Uniform (GreenExpansion ArcEstimate HilbertSchmidtEstimate)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Simple.OpticalComparison (period)
open scoped Real ContDiff
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096

def PhysicalFive {H : Radial.Profile} (F : Forward) (c : ClassicalFacts H)
    (a : ∃ V, HankelProfile 1 (H 0) V) : Prop :=
  ∀ (S : Set Medium) (l : ℕ) (β M : ℝ), S.Nonempty → SimpleFamily S →
    0 < β → β ≤ 1 → 0 ≤ M → 5 ≤ (l:ℝ)+β → S ⊆ Diff.regular l β M →
    ∃ (U : Set Medium) (A : ℝ) (hU : SimpleFamily U) (γ : ℝ) (d : Collar hU γ),
      1 ≤ A ∧ U ⊆ Diff.regular l β M ∧ SmoothBound U A ∧ Approx S U ∧
      Acoustic.ForwardProblem U F ∧ AllBands S U F ∧ MovingBands S U F ∧
      ∃ (s : Survey) (o : Observation) (C B : ℝ),
        o.green = chosenGreenE c (Helmholtz.Main.HankelJets.two_orders c.relations
          c.hankel (Classical.choose_spec a)) ∧ 0 < C ∧ 0 < B ∧
        GreenExpansion d o C B ∧
        (∀ n ∈ U, ∀ m ∈ U,
          2*π*(∫ x in ball (0:Plane) s.b, (Real.sqrt (n.n x)-Real.sqrt (m.n x))^2) ≤
          PhaseLift.energy (period s.b) (PhaseLift.tangent (timeGap s n m))) ∧
        GeometricSurvey d s o F ((l:ℝ)+β) ∧ NativeClippingAt s U F ((l:ℝ)+β) ∧
        ContrastTests s U ∧ ArcEstimate s U ∧ HilbertSchmidtEstimate s U ∧
        ∃ p : DiskData U ((l:ℝ)+β), p.s.model = s.model ∧ p.s.b = s.b ∧
          p.s.D = s.D ∧ p.s.j = s.j ∧ p.s.correct = s.correct ∧ p.s.cosine = s.cosine ∧
          p.s.endpoint = s.endpoint ∧ p.s.entry = s.entry ∧ p.s.center = s.center ∧
          p.s.signal = s.signal ∧ p.s.response = s.response ∧
          Diff.UpperRates (S ∪ U) F ((l:ℝ)+β)

theorem AlignedApproximation.physical_five {H : Radial.Profile} {F : Forward}
    {c : ClassicalFacts H} {a : ∃ V, HankelProfile 1 (H 0) V}
    (h : AlignedApproximation F c a) : PhysicalFive F c a := by
  intro S l β M hne hs hb hv hM hm hr
  obtain ⟨U,A,hU,γ,d,hA,hu,hsmooth,happrox,hF,hcoeff,s,q,C,B,
    hgreen,hC,hB,hrem,hrigid,hgeo,hclip,harc,hhs,bands,disk⟩ :=
    h S l β M hne hs hb hv hM hm hr
  refine ⟨U,A,hU,γ,d,hA,hu,hsmooth,happrox,hF,bands,bands.moving,s,q,C,B,
    hgreen,hC,hB,hcoeff.expansion hrem,?_,hgeo,hgeo.phase_at_survey hclip,
    hgeo.contrasts,harc,hhs,disk⟩
  have he : s.b = (reference d).b := hgeo.radius
  unfold timeGap times
  rw [he]
  exact hrigid
end Helmholtz.Simple.Upper.Incoming.Boundary

namespace Helmholtz.Simple.Diff.LowerAudit
open Set Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple.Diff.Regularization
open Helmholtz.HourD (ClassicalFacts)
set_option maxHeartbeats 3900000

def PhysicalSharp (F : Forward) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ (j : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
    5 ≤ (j:ℝ)+β → 0 < ε → ε ≤ η →
    SimpleFamily (smallClass j β ε) ∧ ForwardProblem (smallClass j β ε) F ∧
    Medium.n '' smallClass j β ε = paperBall j β ε ∧
    (∀ n ∈ paperBall j β ε, ∃! a : Medium, a ∈ smallClass j β ε ∧ a.n = n) ∧
    UpperRates (smallClass j β ε) F ((j:ℝ)+β) ∧
    ∀ D b : ℝ, 0 < D → 0 < b → OptimalRates j β ε D b ∧ SampleRates j β ε D b

theorem SharpPrior.physical_sharp {H : Radial.Profile} {F : Forward}
    (h : SharpPrior F) (c : ClassicalFacts H)
    (unique : ∀ T ⊆ differentiableMedia, ∀ G : Forward, ForwardProblem T G → Agrees T F G) :
    PhysicalSharp F := by
  obtain ⟨η,hη,hh,prior⟩ := h
  refine ⟨η,hη,hh,?_⟩
  intro j β ε hb hv hm he hε
  obtain ⟨hs,hf,im,hu,upper,rates⟩ := prior j β ε hb hv hm he hε
  refine ⟨hs,hf,im,hu,upper,?_⟩
  intro D b hD hd
  have opt := rates D b hD hd
  exact ⟨opt,opt.samples c hm hb hv he hf unique⟩
end Helmholtz.Simple.Diff.LowerAudit

namespace Helmholtz.Instability.P1HS.Cone
open Set Helmholtz.Data Helmholtz.HourD
open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Nontrapping.ShellGain.Arc.Flat (MultiplicativeTrace)
open Helmholtz.Main
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 4096

theorem theorem_1_2_physical {H : Radial.Profile}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) (hankel : ∃ V, HankelProfile 1 (H 0) V)
    (poisson : HourD.B8.PoissonRegularity)
    (expvol : ExpB8.ExponentialVolume) (fixedJacobi : VariationB8.FixedTimeJacobi)
    (direct : SantaloB8.DirectSantalo) (trace : MultiplicativeTrace) :
    ∃ F : Forward, Acoustic.ForwardProblem differentiableMedia F ∧
      (∀ T ⊆ differentiableMedia, ∀ G : Forward, Acoustic.ForwardProblem T G → Agrees T F G) ∧
      PhysicalFive F c hankel ∧ SimpleStability F ∧ PhysicalSharp F := by
  obtain ⟨F,hF,unique,geom,simple,prior⟩ :=
    section_five_independent shortening tube composition c hankel poisson expvol fixedJacobi direct trace
  exact ⟨F,hF,unique,geom.physical_five,simple,prior.physical_sharp c unique⟩

#print axioms theorem_1_2_physical
end Helmholtz.Instability.P1HS.Cone
end
