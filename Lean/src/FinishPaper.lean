import FinishCrossStatic
import FinishB3Hankel
import FinishConsequences
import WFC1FinishPropagation
import WFB3FinishMain
import WFC3FinishMain
import WFC1FinishSphere
import WFC1FinishRules
import WFC1FinishProducts

/-! Section 1. Choose one physical map for the paper, using the same
outgoing normalization in all three results. A single set of external
inputs is shared wherever the same classical theorem is invoked.
There are no existence premises for a coefficient family, a survey,
a pair of counterexamples or a physical observation map. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology ContDiff
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data Strip
open Helmholtz.Critical Helmholtz.Critical.WFC0 Helmholtz.HourD
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.Instability.Patch.WFC1
open WFC1 WFC1.RigidStrip
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (FreeLAP PositiveSpectralTheorem)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal (FiniteSpeed)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Simple.Diff.Regularization (one_map FixedIncident differentiableMedia)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Simple.Upper.Incoming (OpticalSources)
open Helmholtz.Simple.Upper.Incoming.Boundary (NormalVariationFormula)
open Helmholtz.Concentration.BTwo.Ge.BVP (PathOmega SmoothInitialValue)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2048

variable {A : Op ℂ LocalOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {H : Radial.Profile} {ν : Measure Triple}
    {Q : Quantizer}
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)
    (hB : Hankel.Outgoing B) (c : ClassicalFacts H) (o : CoreOptics)
    (hj : BesselNormalization H) (ex : Source.ExteriorExpansion) (hs : Source.SameHankel B H)
    (ck : Source.CompactKernel) (gps : Source.PlaneEstimate)
    (pde : PhysicalPropagation.InteriorTheory) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (g : GreenTesting) (disk : OffWindow.DiskEstimates A)
    (law : Surface.AreaFormula ν) (basis : Surface.HarmonicBasis ν)
    (cal : Surface.StandardChart basis.chart)
    (ordinary : Fixed.Euclidean.Rules Q)
    (speed : FiniteSpeed) (lap : FreeLAP H) (spectral : PositiveSpectralTheorem)
    (hankel : ∃ F, HankelProfile 1 (H 0) F)

include lee w weyl hB c o hj ex hs ck gps pde loc ps i g disk law basis cal
  ordinary speed lap spectral hankel

theorem paper_results (d : FixedIncident) (h₂ : TwoOrders H)
    (fo : OpticalSources) (hn : NormalVariationFormula)
    (ho : PathOmega) (hiv : SmoothInitialValue) :
    ∃ F : Forward, Helmholtz.Main.Paper F := by
  obtain ⟨R,left,comp,func,tay,lo⟩ := ordinary.reduce
  obtain ⟨F,f,uniq⟩ := one_map d ex c
  refine ⟨F,f,uniq,?_,?_,?_⟩
  · exact Helmholtz.Main.nontrapping_part o c hj left comp func tay lo speed lap
      spectral hankel f
  · exact Helmholtz.Main.simple_part o c hj h₂ (fo.formulas c h₂) hn d ex ho hiv f uniq
  intro ε he
  have hT : Acoustic.ForwardProblem {n | small actual ε n} F := by
    intro n hn
    have hr : ContDiff ℝ ∞ n.n := hn.1
    exact f n (show n ∈ differentiableMedia from contDiff_infty.mp hr 1)
  exact theorem_1_3 w weyl.uncut weyl.products hB c o hj ex hs ck gps
    (pde.principle loc lee) loc ps i g (disk.standard loc)
    law basis.spectral cal left comp func tay lo speed lap spectral hankel he hT

/-- The strengthened statement includes the literal supremum moduli,
two separately specified far-field representatives, and a frequency
which attains the lower-window maximum for the very same pairs. -/
theorem section_one_results (d : FixedIncident) (h₂ : TwoOrders H)
    (fo : OpticalSources) (hn : NormalVariationFormula)
    (ho : PathOmega) (hiv : SmoothInitialValue) :
    ∃ F : Forward, Helmholtz.Main.SectionOne F := by
  obtain ⟨F,h⟩ := paper_results lee w weyl hB c o hj ex hs ck gps pde loc ps i g disk
    law basis cal ordinary speed lap spectral hankel d h₂ fo hn ho hiv
  exact ⟨F,h.section_one c o⟩

#print axioms paper_results
#print axioms section_one_results
end Helmholtz.Instability.P1HS.Cone
end
