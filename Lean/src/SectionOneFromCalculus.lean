import PaperB8
import B8Interior
import FromCalculus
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
open Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
include lee in
theorem section_one_from_calculus {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) {d j : ℕ}
    (hG : ScalarGreen) (lq : Fixed.Euclidean.Linear Q) (left : Fixed.Left Q)
    (hQ : WeakFourier Q d) (ht : BinaryTaylor Q j) (g : Fixed.Euclidean.Positive Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP H) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (H 0) V) (poisson : HourD.B8.PoissonRegularity)
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)

    (pr : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (disk : OffWindow.DiskEstimates A)
    (law : Surface.AreaFormula ν) {U : SphereChart (Waves ν)} (harm : Surface.SpectralData U)
    (cal : Surface.StandardChart U)
    (hj : JacobiSignFormula) (hn : NormalVariationFormula) (hw : PolarJacobiFormula)
    (hl : SantaloIdentity) (trace : MultiplicativeTrace) :
    ∃ F : Forward, Helmholtz.Main.SectionOne F ∧ Helmholtz.Main.Block41.Proposition41 := by
  have rules := physical_rules hG lq left hQ ht g
  obtain ⟨R,p,z,f,t,l⟩ := rules.reduce
  obtain ⟨F,h⟩ := common_paper lee shortening tube composition c p z f t l speed lap spec
    hankel poisson w weyl pr loc ps (Source.LocalGraph.regular c) disk law harm cal hj hn hw hl trace
  have optics : CoreOptics := ⟨Peano.linearPeano,shortening,tube,composition⟩
  exact ⟨F,h.section_one c optics,
    (Helmholtz.Main.stability_from_euclidean shortening tube composition c rules
      speed lap spec hankel poisson).2⟩

#print axioms section_one_from_calculus
end Helmholtz.Instability.P1HS.Cone
end
