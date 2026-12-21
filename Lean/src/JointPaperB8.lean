import CriticalB8
import FinishConsequences
import JacobiB8
import VariationB8
import B8Unified
import TwoOrdersFromProfile
import SurveyB8
import FinishB4Family
import FinishB4Open

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open MeasureTheory Set Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Simple.Upper.Uniform (RealCoefficients ActualRemainder)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Simple.OpticalComparison (period)
open scoped Real ContDiff
/-- Output for the whole approximation class chosen before the pair and frequency. -/
def CommonApproximation {H : Radial.Profile} (F : Forward) (c : ClassicalFacts H)
    (a : ∃ V, HankelProfile 1 (H 0) V) : Prop :=
  ∀ (S : Set Medium) (l : ℕ) (β M : ℝ), S.Nonempty → SimpleFamily S →
    0 < β → β ≤ 1 → 0 ≤ M → 5 ≤ (l:ℝ)+β → S ⊆ Diff.regular l β M →
    ∃ (U : Set Medium) (A : ℝ) (hU : SimpleFamily U) (γ : ℝ) (d : Collar hU γ),
      1 ≤ A ∧ U ⊆ Diff.regular l β M ∧ SmoothBound U A ∧ Approx S U ∧
      Acoustic.ForwardProblem U F ∧ RealCoefficients d ∧
      ∃ (s : Survey) (o : Observation) (C B : ℝ),
        o.green = chosenGreenE c (Helmholtz.Main.HankelJets.two_orders c.relations
          c.hankel (Classical.choose_spec a)) ∧ 0 < C ∧ 0 < B ∧
        (∀ n ∈ U, ∀ k : ℝ, 1 ≤ k → ActualRemainder d o C B n k) ∧
        (∀ n ∈ U, ∀ m ∈ U,
          2*π*(∫ x in ball (0:Plane) (reference d).b, (Real.sqrt (n.n x)-Real.sqrt (m.n x))^2) ≤
          PhaseLift.energy (period (reference d).b) (PhaseLift.tangent (timeGap (reference d) n m))) ∧
        GeometricSurvey d s o F ((l:ℝ)+β) ∧ NativeClippingAt (reference d) U F ((l:ℝ)+β)
end Helmholtz.Simple.Upper.Incoming.Boundary
end
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open _root_.Helmholtz.Instability.P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Strip
open Helmholtz.HourD
open Helmholtz.Instability.Patch.WFC1
open WFC1 WFC1.RigidStrip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2048


open Helmholtz.Data Helmholtz.Critical Helmholtz.Critical.WFC0
variable {A : Op ℂ LocalOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {H : Radial.Profile} {ν : Measure Triple}

variable {T : Forward} {ε : ℝ}

open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.PhysicalPrior
open Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (HankelProfile)

open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Trace (contrast lifted powerEnergy)
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Nontrapping.ShellGain.Annulus (Annular general)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open scoped ContDiff Topology
open Helmholtz.Main
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Nontrapping.ShellGain.Arc.Flat (MultiplicativeTrace)
include lee in
theorem paper_with_adaptive_window {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) (p : Fixed.Left Q) (z : Fixed.Composition Q)
    (f : Fixed.Functional Q) (t : Fixed.ScalarTaylor) (l : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP H) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (H 0) V) (poisson : HourD.B8.PoissonRegularity)
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)

    (pr : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (disk : OffWindow.DiskEstimates A)
    (law : Surface.AreaFormula ν) {U : SphereChart (Waves ν)} (harm : Surface.SpectralData U)
    (cal : Surface.StandardChart U)
    (criterion : ConjugateCriterion) (fixedJacobi : VariationB8.FixedTimeJacobi) (hw : PolarJacobiFormula)
    (hl : SantaloIdentity) (trace : MultiplicativeTrace) :
    ∃ F : Forward, Helmholtz.Main.SectionOne F ∧ CommonApproximation F c hankel ∧
      ∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.AdaptiveConclusion ε F := by
  have hj := jacobi_sign_of_criterion criterion
  have hn := VariationB8.normal_variation fixedJacobi
  obtain ⟨F,hF,unique⟩ := one_map (Helmholtz.HourD.B8.fixed_from_poisson c poisson)
    (Source.exterior_proved c) c
  obtain ⟨V,hV⟩ := hankel
  have jets := Helmholtz.Main.HankelJets.two_orders c.relations c.hankel hV
  have jn := Source.BesselFlux.normalization c
  let o : CoreOptics := ⟨Peano.linearPeano,shortening,tube,composition⟩
  obtain ⟨failure,moving⟩ := adaptive_high_from_rows lee shortening tube composition c p z f t l speed lap spec ⟨V,hV⟩
    poisson w weyl pr loc ps i disk law harm cal hF
  have paper : Helmholtz.Main.Paper F := ⟨hF,unique,
    Helmholtz.Main.nontrapping_part o c jn p z f t l speed lap spec ⟨V,hV⟩ hF,
    Helmholtz.Simple.Diff.LowerAudit.simple_stability shortening tube composition c jn
      poisson (Source.exterior_proved c) jets hj hn hw hl trace hF,
    failure⟩
  refine ⟨F,paper.section_one c o,?_,moving⟩
  intro S l' β M hne hs hb hv hM hm hr
  obtain ⟨U',A',hA,hU,hu,hbnd,approx⟩ :=
    Helmholtz.Simple.Diff.Smoothing.smooth_family_exact
      (Helmholtz.Simple.Diff.Smoothing.simple_open Peano.linearPeano) hs hb hv hM hm hr
  have ne : U'.Nonempty := by
    obtain ⟨n,hn'⟩ := hne
    obtain ⟨u,hu',_⟩ := approx n hn'
    exact ⟨u 0,hu' 0⟩
  obtain ⟨γ,d⟩ := collar_exists hU ne
  have fU := physical_restrict hv hm hu hF
  obtain ⟨real,s,q,C,B',hq,hC,hB,remainders,rigidity,valid⟩ :=
    survey_with_remainders d ne hbnd hj hw hl hn c shortening tube composition
      ⟨V,hV⟩ trace hu hb hv hm
  exact ⟨U',A',hU,γ,d,hA,hu,hbnd,approx,fU,real,s,q,C,B',hq,hC,hB,remainders,rigidity,valid F fU⟩

#print axioms paper_with_adaptive_window
#print axioms Helmholtz.Main.nontrapping_part
#print axioms Helmholtz.Simple.Diff.LowerAudit.simple_stability
#print axioms adaptive_high_from_rows
end Helmholtz.Instability.P1HS.Cone
end


