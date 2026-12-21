import SectionOneFromCalculus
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
theorem unified_from_calculus {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) {d j : ℕ}
    (hG : ScalarGreen) (lq : Fixed.Euclidean.Linear Q) (left : Fixed.Left Q)
    (hQ : WeakFourier Q d) (ht : BinaryTaylor Q j) (g : Fixed.Euclidean.Positive Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP H) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (H 0) V) (poisson : HourD.B8.PoissonRegularity)
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)

    (pde : PhysicalPropagation.InteriorTheory) (loc : Localization A) (ps : Pseudolocal A)
    (disk : OffWindow.DiskEstimates A)
    (law : Surface.AreaFormula ν) (basis : Surface.HarmonicBasis ν)
    (cal : Surface.StandardChart basis.chart)
    (hj : JacobiSignFormula) (hn : NormalVariationFormula) (hw : PolarJacobiFormula)
    (hl : SantaloIdentity) (trace : MultiplicativeTrace) :
    ∃ (F : Forward) (K : Helmholtz.Main.Angular.KernelFamily),
      Helmholtz.Main.Unified F K ∧ Helmholtz.Main.Block41.Proposition41 := by
  obtain ⟨F,h,block⟩ := section_one_from_calculus lee shortening tube composition c
    hG lq left hQ ht g speed lap spec hankel poisson w weyl (pde.principle loc lee) loc ps
    disk law basis.spectral cal hj hn hw hl trace
  obtain ⟨K,hK⟩ := Helmholtz.Main.Angular.angular_kernel c h.results.physical
  obtain ⟨J,hJ,est⟩ := Manuscript.manuscript_lens_estimates (lee:=lee) w weyl
    HankelDecay.Horizontal.column_outgoing c
    (Source.BesselFlux.normalization c) (Source.exterior_proved c)
    (HankelDecay.Horizontal.column_same c) Source.compact_kernel_proved
    (Source.Multiplier.plane_of_green c) pde loc ps (Source.LocalGraph.regular c)
    ProbeEnergy.tested disk law basis cal
  have linked := Manuscript.link_lenses h.results hK J (fun k hk => (hJ k hk).2) est
  exact ⟨F,K,Helmholtz.Main.assemble h hK linked,block⟩

#print axioms unified_from_calculus
end Helmholtz.Instability.P1HS.Cone
end
