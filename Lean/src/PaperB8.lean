import Native13
import B8Unified
import TwoOrdersFromProfile
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Strip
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
theorem common_paper {Q : Quantizer}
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
    (hj : JacobiSignFormula) (hn : NormalVariationFormula) (hw : PolarJacobiFormula)
    (hl : SantaloIdentity) (trace : MultiplicativeTrace) :
    ∃ F : Forward, Helmholtz.Main.Paper F := by
  obtain ⟨F,hF,unique⟩ := one_map (Helmholtz.HourD.B8.fixed_from_poisson c poisson)
    (Source.exterior_proved c) c
  obtain ⟨V,hV⟩ := hankel
  have jets := Helmholtz.Main.HankelJets.two_orders c.relations c.hankel hV
  have jn := Source.BesselFlux.normalization c
  let o : CoreOptics := ⟨Peano.linearPeano,shortening,tube,composition⟩
  exact ⟨F,hF,unique,
    Helmholtz.Main.nontrapping_part o c jn p z f t l speed lap spec ⟨V,hV⟩ hF,
    Helmholtz.Simple.Diff.LowerAudit.simple_stability shortening tube composition c jn
      poisson (Source.exterior_proved c) jets hj hn hw hl trace hF,
    high_from_rows lee shortening tube composition c p z f t l speed lap spec ⟨V,hV⟩
      poisson w weyl pr loc ps i disk law harm cal hF⟩

#print axioms common_paper
#print axioms Helmholtz.Main.nontrapping_part
#print axioms Helmholtz.Simple.Diff.LowerAudit.simple_stability
#print axioms high_from_rows
end Helmholtz.Instability.P1HS.Cone
end
