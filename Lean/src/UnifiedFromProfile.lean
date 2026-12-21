import MainTheorems
import MainIncident
import B8Normalization
import ExteriorRate
import TwoOrdersFromProfile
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
    (hs : Source.SameHankel B H)
    (ck : Source.CompactKernel) (gps : Source.PlaneEstimate)
    (pde : PhysicalPropagation.InteriorTheory) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (g : GreenTesting) (disk : OffWindow.DiskEstimates A)
    (law : Surface.AreaFormula ν) (basis : Surface.HarmonicBasis ν)
    (cal : Surface.StandardChart basis.chart)
    (ordinary : Fixed.Euclidean.Rules Q)
    (speed : FiniteSpeed) (lap : FreeLAP H) (spectral : PositiveSpectralTheorem)
    (hankel : ∃ F, HankelProfile 1 (H 0) F)

include lee w weyl hB c o hs ck gps pde loc ps i g disk law basis cal
  ordinary speed lap spectral hankel

theorem unified_from_profile (reg : Helmholtz.HourD.B8.PoissonRegularity)
    (fo : OpticalSources) (hn : NormalVariationFormula)
    (ho : PathOmega) (hiv : SmoothInitialValue) :
    ∃ (F : Forward) (K : Helmholtz.Main.Angular.KernelFamily), Helmholtz.Main.Unified F K := by
  obtain ⟨V,hV⟩ := hankel
  exact unified_results lee w weyl hB c o (Source.BesselFlux.normalization c)
    (Helmholtz.HourD.Exterior.exterior c ⟨V,hV⟩) hs ck gps pde loc ps i g disk
    law basis cal ordinary speed lap spectral ⟨V,hV⟩
    (Helmholtz.HourD.B8.fixed_from_poisson c reg)
    (Helmholtz.Main.HankelJets.two_orders c.relations c.hankel hV) fo hn ho hiv

#print axioms unified_from_profile
end Helmholtz.Instability.P1HS.Cone
end
