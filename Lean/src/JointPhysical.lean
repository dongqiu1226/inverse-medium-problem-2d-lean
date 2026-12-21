import GreenJets
import CommonDiskAction
import ChartTransfer
import PhysicalQuantizer
import ReleaseB8
import B8Interior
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
open WFC1.RigidStrip.Surface
open Helmholtz.Instability.Sphere
include lee in
theorem joint_physical_results {R : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) {r j : ℕ}
    (hG : SimpleGreen)
    (hR : WeakFourier R r) (ht : BinaryTaylor R j) (g : TestGarding)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP H) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (H 0) V) (poisson : HourD.B8.PoissonRegularity)
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)

    (pde : PhysicalPropagation.InteriorTheory)
    (loc : ∃ B, UncutPairing B ∧ Localization B)
    (ps : ∃ B, UncutPairing B ∧ Pseudolocal B)
    (ordinary : OffWindow.OrdinaryLeft)
    (localLeft : ∃ B, UncutPairing B ∧ OffWindow.LeftLocal B)
    (unit : ∃ B, UncutPairing B ∧ OffWindow.UnitCutoff B)
    (infty : ∃ B, UncutPairing B ∧ OffWindow.InfinityPrinciple B)
    (support : ∃ B, UncutPairing B ∧ OffWindow.WeylSupport B)
    (law : Surface.AreaFormula ν) (basis : Surface.HarmonicBasis ν)
    (cal : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ} {D : Set ℂ} {a : ℝ} {f : ℂ → Triple}
      (bg : M.Background) (hd : D ⊆ Metric.closedBall (0:ℂ) 2) (r : IsRound M a D f),
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) →
        StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        let p := Classical.choice (Surface.transfer law bg hd r)
        ∃ Ψ : MicrolocalClass (Waves ν), ChartSymbols M D k Ψ ∧
          FunctionalSymbol basis.chart M a k Ψ ∧ EllipticInverse basis.chart a k Ψ ∧
          RightCut p k Ψ ∧ OutputCut p k Ψ ∧ SupportProducts basis.chart k Ψ ∧
          Conjugation basis.chart M a D Ψ)
    (expvol : ExpB8.ExponentialVolume) (fixedJacobi : VariationB8.FixedTimeJacobi)
    (direct : SantaloB8.DirectSantalo) (trace : MultiplicativeTrace) :
    ∃ (F : Forward) (K : Helmholtz.Main.Angular.KernelFamily), Helmholtz.Main.Unified F K ∧ Helmholtz.Main.Block41.Proposition41 ∧
      (∃ η : ℝ, 0 < η ∧ ∀ (j : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
        5 ≤ (j:ℝ)+β → 0 < ε → ε ≤ η →
          Helmholtz.Interfaces.SimpleFamily (Helmholtz.P1S5Flow.smallClass j β ε) ∧
          Helmholtz.Acoustic.ForwardProblem (Helmholtz.P1S5Flow.smallClass j β ε) F ∧
          ∀ D b : ℝ, 0 < D → 0 < b →
            Helmholtz.Simple.Diff.LowerAudit.LowerRates j β ε D b) ∧
      FullApproximation F c hankel ∧
      ∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.AdaptiveConclusion ε F := by
  obtain ⟨_,pl,hl⟩ := loc
  obtain ⟨_,pp,hp⟩ := ps
  obtain ⟨_,pa,ha⟩ := localLeft
  obtain ⟨_,pu,hu⟩ := unit
  obtain ⟨_,pi,hi⟩ := infty
  obtain ⟨_,psu,hsu⟩ := support
  have localize := OffWindow.transfer_localization pl weyl.uncut hl
  obtain ⟨Q,lq,left,hQ⟩ := realize_left hR
  have rules := physical_rules hG.scalar lq left hQ (hQ.transfer hR ht) (g.positive left)
  obtain ⟨Q',p,z,f,t,l⟩ := rules.reduce
  obtain ⟨F,K,h,lower,approximation,moving⟩ :=
    complete_readings_b8 lee shortening tube composition c p z f t l speed lap spec hankel
      poisson w weyl (pde.principle localize lee) localize
      (OffWindow.transfer_pseudolocal pp weyl.uncut hp) (Source.LocalGraph.regular c)
      ordinary (OffWindow.transfer_local pa weyl.uncut ha) (OffWindow.transfer_unit pu weyl.uncut hu)
      (OffWindow.transfer_infinity pi weyl.uncut hi) (OffWindow.transfer_support psu weyl.uncut hsu)
      law basis.spectral (Surface.standard_from_area law cal) expvol fixedJacobi direct trace
  exact ⟨F,K,h,(Helmholtz.Main.stability_on_readings shortening tube composition c rules
    speed lap spec hankel).2,lower,approximation,moving⟩

#print axioms joint_physical_results
#check joint_physical_results
end Helmholtz.Instability.P1HS.Cone
end



