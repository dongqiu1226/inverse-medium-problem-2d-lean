import Map21
import JointB10
import SphereInverse
import ChartLocal21
import CommonDiskAction

/-! All three sections use the forward map from the physical simple
family construction. The nontrapping component is derived from the
same experiment that gives the band and short-time observations. -/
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
include lee in
theorem integrated_results_21 {R : Quantizer}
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
    (interior : LaplaceInterior) (embedding : LocalEmbedding)
    (cal : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ} {D : Set ℂ} {a : ℝ} {f : ℂ → Triple}
      (bg : M.Background) (hd : D ⊆ Metric.closedBall (0:ℂ) 2) (r : IsRound M a D f),
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) →
        StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        let p := Classical.choice (Surface.transfer law bg hd r)
        ∃ Ψ : MicrolocalClass (Waves ν), ChartSymbols M D k Ψ ∧
          FunctionalSymbol basis.chart M a k Ψ ∧
          ResolventProduct basis.chart Ψ ∧ SeparatedDerivative basis.chart k Ψ ∧
          SpatialTail f k Ψ ∧ OutputCut p k Ψ ∧ SupportProducts basis.chart k Ψ ∧
          Conjugation basis.chart M a D Ψ)
    (expvol : ExpB8.ExponentialVolume) (fixedJacobi : VariationB8.FixedTimeJacobi)
    (direct : SantaloB8.DirectSantalo) (trace : MultiplicativeTrace) :
    ∃ (F : Forward) (K : Helmholtz.Main.Angular.KernelFamily) (Q : Quantizer),
      Fixed.Left Q ∧ WeakFourier Q r ∧ MeasuredFamilies H F Q ∧
      PhysicalStability ∧ Block41.Proposition41 ∧ Helmholtz.Main.Unified F K ∧
      PhysicalFive F c hankel ∧
      Helmholtz.Simple.Diff.LowerAudit.PhysicalSharp F ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.SameDiagonal ε F) ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Main.IndependentReadings ε F K) ∧
      (∀ ε p θ : ℝ, 0 < ε → 0 < p → 0 < θ → Helmholtz.Main.FixedReadings ε p θ F K) ∧
      (∀ S : Set Medium, Helmholtz.Interfaces.SimpleFamily S →
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ) := by
  obtain ⟨_,pl,hl⟩ := loc
  obtain ⟨_,pp,hp⟩ := ps
  obtain ⟨_,pa,ha⟩ := localLeft
  obtain ⟨_,pu,hu⟩ := unit
  obtain ⟨_,pi,hi⟩ := infty
  obtain ⟨_,psu,hsu⟩ := support
  have localize := OffWindow.transfer_localization pl weyl.uncut hl
  obtain ⟨Q,lq,leftQ,hQ⟩ := realize_left hR
  have rules := physical_rules hG.scalar lq leftQ hQ (hQ.transfer hR ht) (g.positive leftQ)
  have chartLaw : Surface.StandardChart basis.chart := by
    apply Surface.standard_from_area law
    intro M U a f bg hd hround k hk hs hz
    obtain ⟨Ψ,sym,funct,res,der,tail,out,prod,conj⟩ := cal bg hd hround k hk hs hz
    exact ⟨Ψ,sym,funct,inverse_from_products basis.spectral.resolution hk sym prod res der,
      right_cut_from_gap _ hk sym conj.confined tail,out,prod,conj⟩
  obtain ⟨F,hF,unique,geometry,simple,sharp⟩ :=
    theorem_1_2_physical shortening tube composition c hankel poisson expvol fixedJacobi direct trace
  obtain ⟨J,hJ,est,_,fail⟩ := section_six_b10 lee shortening tube composition c hG.scalar lq leftQ
    hQ (hQ.transfer hR ht) (g.positive leftQ) speed lap spec hankel poisson w weyl pde localize
    (OffWindow.transfer_pseudolocal pp weyl.uncut hp) ordinary
    (OffWindow.transfer_local pa weyl.uncut ha) (OffWindow.transfer_unit pu weyl.uncut hu)
    (OffWindow.transfer_infinity pi weyl.uncut hi) (OffWindow.transfer_support psu weyl.uncut hsu)
    law basis chartLaw
  obtain ⟨critical,detector⟩ := fail F hF
  let o : CoreOptics := ⟨Peano.linearPeano,shortening,tube,composition⟩
  have m := measured_families shortening tube composition c leftQ rules speed lap spec hankel
    interior embedding hF
  have paper : Helmholtz.Main.Paper F := ⟨hF,unique,m.increasing,simple,critical⟩
  obtain ⟨K,hK⟩ := Helmholtz.Main.Angular.angular_kernel c hF
  have linked := Manuscript.link_lenses paper hK J (fun k hk => (hJ k hk).2) est
  have u := Helmholtz.Main.assemble (paper.section_one c o) hK linked
  obtain ⟨stability,rows⟩ := m.all.stability
  exact ⟨F,K,Q,leftQ,hQ,m,stability,rows,u,geometry,sharp,detector,
    fun ε he => u.same_readings (detector ε he),fun _ _ _ he hp ht => u.fixed_readings he hp ht,
    fun S hs => rows S (Or.inl (Block41.simple_family hs))⟩

#print axioms integrated_results_21
#check integrated_results_21
end Helmholtz.Instability.P1HS.Cone
end
