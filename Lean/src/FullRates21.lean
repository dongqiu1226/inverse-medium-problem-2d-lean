import CompactResults21
import FlowDependence21
import CutFromAction
import UnmaskUnit
import JointPlane21
import Standalone21

/-! All observations use one physical forward map. Neither continuous
dependence of the rays nor a spectral cutoff error is supplied as data. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open Helmholtz.Instability.P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Strip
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

open Helmholtz.Instability.Sphere
open WFC1.RigidStrip.Surface
open Helmholtz.Main.Evaluation.DiskScale (LaplaceInterior LocalEmbedding)
open WFC1.RigidStrip.Surface.DiskClass
include lee in
theorem full_rates_21 {R : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) {r j : ℕ}
    (hG : SimpleGreen)
    (hR : WeakFourier R r) (ht : BinaryTaylor R j) (g : TestGarding)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP H) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (H 0) V) (poisson : HourD.B8.PoissonRegularity)
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)

    (pde : PhysicalPropagation.PlaneTheory)
    (loc : Localization A)
    (ps : Pseudolocal A)
    (ordinary : OffWindow.OrdinaryLeft)
    (localLeft : OffWindow.LeftLocal A)
    (infty : OffWindow.InfinityPrinciple A)
    (support : OffWindow.WeylSupport A)
    (law : Surface.AreaFormula ν) (basis : Surface.HarmonicBasis ν)
    (interior : LaplaceInterior) (embedding : LocalEmbedding)
    (coherent : CoherentEvaluation A) (samples : SampleEstimate A)
    (exterior : ExteriorEstimate A)
    (compactProfile : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ}
      {U : Set ℂ} {a : ℝ} {f : ℂ → Triple} (p : Transfer ν M a U f),
      IsConformal f U → (∀ x ∈ phaseOpen M U, 0 < chartEnergy f x) →
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        CompactAction A p basis.chart k)
    (finiteComposition : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ}
      {U : Set ℂ} {a : ℝ} {f : ℂ → Triple} (p : Transfer ν M a U f),
      IsConformal f U → (∀ x ∈ phaseOpen M U, 0 < chartEnergy f x) →
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        OrdinaryComposition A p basis.chart k)
    (transport : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ}
      {U : Set ℂ} {a : ℝ} {f : ℂ → Triple} (p : Transfer ν M a U f),
      IsConformal f U → (∀ x ∈ phaseOpen M U, 0 < chartEnergy f x) →
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        CompactEgorov A p basis.chart k)
    (expvol : ExpB8.ExponentialVolume) (fixedJacobi : VariationB8.FixedTimeJacobi)
    (direct : SantaloB8.DirectSantalo) (trace : MultiplicativeTrace) :
    ∃ (F : Forward) (K : Helmholtz.Main.Angular.KernelFamily) (Q : Quantizer),
      Fixed.Left Q ∧ WeakFourier Q r ∧ MeasuredFamilies H F Q ∧
      Helmholtz.Acoustic.ForwardProblem differentiableMedia F ∧
      CommonMaximum F ∧ IncreasingStability F ∧ LimitRays ∧
      (∀ S : Set Medium,
        (FamilyHypotheses S FullC11 → PointwiseRates S 2 (4/5) 2) ∧
        (FamilyHypotheses S PlaneH52 → PointwiseRates S (5/2) (3/4) (3/2))) ∧
      UniformCalculus Q ∧ Helmholtz.Simple.Diff.LowerAudit.Coefficients.RawBounds ∧
      Helmholtz.Main.SamePeaks F K ∧ PhysicalStability ∧ Block41.Proposition41 ∧ Helmholtz.Main.Unified F K ∧
      PhysicalFive F c hankel ∧
      Helmholtz.Simple.Diff.LowerAudit.PhysicalSharp F ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.SameDiagonal ε F) ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Main.IndependentReadings ε F K) ∧
      (∀ ε p θ : ℝ, 0 < ε → 0 < p → 0 < θ → Helmholtz.Main.FixedReadings ε p θ F K) ∧
      (∀ S : Set Medium, Helmholtz.Interfaces.SimpleFamily S →
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ) := by
  obtain ⟨F,K,Q,left,hQ,m,uniform,raw,peaks,stab,block,u,rest⟩ :=
    compact_results_21 lee shortening tube composition c hG hR ht g speed lap spec hankel
      poisson w weyl pde loc ps ordinary localLeft
      (DiskClass.unmask_unit w.sequences.2.2 loc ps (DiskClass.disk_front loc samples exterior))
      infty support law basis
      interior embedding coherent samples exterior smooth_dependence compactProfile
      (fun p hf hp k hk hs hz => residual_cut w.sequences.2.2
        (fun n => inv_pos.mpr (zero_lt_one.trans_le (hk n))) hz basis.spectral.resolution (compactProfile p hf hp k hk hs hz)
          (finiteComposition p hf hp k hk hs hz))
      finiteComposition transport expvol fixedJacobi direct trace
  have hF := u.sectionOne.results.physical
  refine ⟨F,K,Q,left,hQ,m,hF,common_maximum c hF,m.increasing,m.limit_rays,?_,
    uniform,raw,peaks,stab,block,u,rest⟩
  exact fun S => ⟨fun h => ((stab S).1 h).pointwise,fun h => ((stab S).2 h).pointwise⟩

#print axioms full_rates_21
#check full_rates_21
end Helmholtz.Instability.P1HS.Cone
end
