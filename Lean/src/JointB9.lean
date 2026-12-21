import SimpleBlock
import B8Interior
import PhysicalLocal
import WFC1FinishSphere
import WFC1FinishPropagation
import AlignedB9
import SharpTransfer
import DetectorB9
import FixedB9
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
include lee in
theorem joint_readings_b9 {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) {d j : ℕ}
    (hG : ScalarGreen) (lq : Fixed.Euclidean.Linear Q) (leftQ : Fixed.Left Q)
    (hQ : WeakFourier Q d) (ht : BinaryTaylor Q j) (g : Fixed.Euclidean.Positive Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP H) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (H 0) V) (poisson : HourD.B8.PoissonRegularity)
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)

    (pde : PhysicalPropagation.InteriorTheory) (loc : Localization A) (ps : Pseudolocal A)
    (left : OffWindow.OrdinaryLeft)
    (localLeft : OffWindow.LeftLocal A) (unit : OffWindow.UnitCutoff A)
    (infty : OffWindow.InfinityPrinciple A) (support : OffWindow.WeylSupport A)
    (law : Surface.AreaFormula ν) (basis : Surface.HarmonicBasis ν)
    (cal : Surface.StandardChart basis.chart)
    (expvol : ExpB8.ExponentialVolume) (fixedJacobi : VariationB8.FixedTimeJacobi)
    (direct : SantaloB8.DirectSantalo) (trace : MultiplicativeTrace) :
    ∃ (F : Forward) (K : Helmholtz.Main.Angular.KernelFamily), Helmholtz.Main.Unified F K ∧
      AlignedApproximation F c hankel ∧
      Helmholtz.Simple.Diff.LowerAudit.SharpPrior F ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.SameDiagonal ε F) ∧
      (∀ ε p θ : ℝ, 0 < ε → 0 < p → 0 < θ → Helmholtz.Main.FixedReadings ε p θ F K) ∧
      (∀ S : Set Medium, Helmholtz.Interfaces.SimpleFamily S →
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ) := by
  have rules := physical_rules hG lq leftQ hQ ht g
  obtain ⟨R,p,z,f,t,l⟩ := rules.reduce
  obtain ⟨F,K,u,low,geo,ad⟩ := complete_readings_b8 lee shortening tube composition c p z f t l
    speed lap spec hankel poisson w weyl (pde.principle loc lee) loc ps (Source.LocalGraph.regular c) left localLeft unit infty support
    law basis.spectral cal expvol fixedJacobi direct trace
  have r := u.sectionOne.results
  let o : CoreOptics := ⟨Peano.linearPeano,shortening,tube,composition⟩
  have aligned := geo.aligned r.physical o expvol fixedJacobi direct trace
  have mixed := aligned.mixed
  obtain ⟨simple,sharp⟩ := Helmholtz.Simple.Diff.LowerAudit.sharp_from_upper c
    (fun j β hb hv hm => mixed.upper r.unique j β hb hv hm) low
  have detector (ε : ℝ) (he : 0 < ε) : Helmholtz.Critical.WFC0.B8Moving.SameDiagonal ε F := by
    refine Helmholtz.Critical.WFC0.B8Moving.simultaneous_detector c ?_ (ad ε he)
    intro n hn
    have hr : ContDiff ℝ ∞ n.n := hn.1
    exact r.physical n (show n ∈ differentiableMedia from
      hr.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num))
  have critical : HighWindowFailure F := by
    intro ε he
    obtain ⟨windows,signal⟩ := (detector ε he).project
    exact ⟨windows.ordinary,signal,fun _ _ hp ht => (u.fixed_readings he hp ht).corollary⟩
  have paper : Helmholtz.Main.Paper F :=
    ⟨r.physical,r.unique,r.nontrapping,simple,critical⟩
  have rows := Block41.Rows41.direct shortening tube composition c p z f t l speed lap spec hankel poisson
  exact ⟨F,K,Helmholtz.Main.assemble (paper.section_one c o) u.physical u.lenses,aligned,
    sharp,detector,fun _ _ _ he hp ht => u.fixed_readings he hp ht,
    fun S hs => rows S (Or.inl (Block41.simple_family hs))⟩

#print axioms joint_readings_b9
end Helmholtz.Instability.P1HS.Cone
end






