import FinishPaper
import UnifiedObservations

/-! Public entry. Class C, main.tex 139–165, 193–214, 254–277,
298–347, 2281–2304, 2489–2517. Only the named external statements
of FinishPaper are inputs. The common map, kernels and lens family
are produced inside the proof. -/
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

theorem unified_results (d : FixedIncident) (h₂ : TwoOrders H)
    (fo : OpticalSources) (hn : NormalVariationFormula)
    (ho : PathOmega) (hiv : SmoothInitialValue) :
    ∃ (F : Forward) (K : Helmholtz.Main.Angular.KernelFamily), Helmholtz.Main.Unified F K := by
  obtain ⟨F,h⟩ := section_one_results lee w weyl hB c o hj ex hs ck gps pde loc ps i g disk
    law basis cal ordinary speed lap spectral hankel d h₂ fo hn ho hiv
  obtain ⟨K,hK⟩ := Helmholtz.Main.Angular.angular_kernel c h.results.physical
  obtain ⟨J,hJ,est⟩ := Manuscript.manuscript_lens_estimates (lee:=lee) w weyl hB c
    hj ex hs ck gps pde loc ps i g disk law basis cal
  have linked := Manuscript.link_lenses h.results hK J (fun k hk => (hJ k hk).2) est
  exact ⟨F,K,Helmholtz.Main.assemble h hK linked⟩

#print axioms unified_results
end Helmholtz.Instability.P1HS.Cone
end
