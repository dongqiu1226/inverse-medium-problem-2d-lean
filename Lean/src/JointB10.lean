import FiveB10
import CriticalPublic
import SameReadings
import SimpleBlock
noncomputable section
namespace Helmholtz.Main
open Set Filter MeasureTheory
open scoped Topology ContDiff Real
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Instability Helmholtz.Instability.P1HS
open Helmholtz.Instability.P1HS.Cone.Manuscript (hsSize)
open Helmholtz.Critical Helmholtz.Critical.WFC0 Helmholtz.Critical.WFC0.B8Moving
open Angular
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 3600000
variable {ε : ℝ} {F : Forward} {L : KernelFamily}

def IndependentReadings (ε : ℝ) (F : Forward) (L : KernelFamily) : Prop :=
    ∃ (x : ℝ → Pair ε) (N k : ℝ → ℝ) (a b d : ℝ),
      actual.free ∈ family x ∧ (∀ n ∈ family x, small actual ε n ∧ rays actual 5 n) ∧
      (∀ K, actual.conjugate (x K).val.1 ∧ actual.conjugate (x K).val.2) ∧
      IsCompact (actual.contrast '' family x) ∧
      Tendsto (fun K => actual.contrast (x K).val.1) atTop (𝓝 0) ∧
      Tendsto (fun K => actual.contrast (x K).val.2) atTop (𝓝 0) ∧
      CriticalRates gap (err F) x N ∧ AdaptiveRates (err F) x N ∧
      0 < a ∧ a < b ∧ 0 < d ∧ Tendsto k atTop atTop ∧
      (∀ β : ℝ, 0 < β → ∀ᶠ K in atTop, k K < K^β) ∧
      ∀ G H : ℝ → Forward,
        (∀ K, ForwardProblem {(x K).val.1} (G K)) →
        (∀ K, ForwardProblem {(x K).val.2} (H K)) →
        ∀ {ι : Type} (e : ℝ → HilbertBasis ι ℂ (Waves arc)),
        (∀ D β : ℝ, 0 < D → 0 < β → β < 1 →
          Tendsto (fun K : ℝ => K^D * maximum (twinReading x G H K) (Icc (K^β) K)) atTop (𝓝 0)) ∧
        (∀ D : ℝ, 0 < D →
          Tendsto (fun K : ℝ => K^D * fixedHS L (e K) (x K) (Icc (adaptive N K) K)) atTop (𝓝 0)) ∧
        (∀ p : ℝ, 0 < p → Tendsto (fun K => K^p * twinReading x G H K (k K)) atTop atTop) ∧
        ∀ᶠ K in atTop, b*N K < adaptive N K ∧ k K ∈ Icc (a*N K) (b*N K) ∧
          maximum (twinReading x G H K) (Icc (a*N K) (b*N K)) = twinReading x G H K (k K) ∧
          fixedHS L (e K) (x K) (Icc (a*N K) (b*N K)) = twinReading x G H K (k K) ∧
          d * Real.sqrt (N K) * gap (x K) ≤ twinReading x G H K (k K)
end Helmholtz.Main
end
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
theorem joint_readings_b10 {Q : Quantizer}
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
      PhysicalFive F c hankel ∧
      Helmholtz.Simple.Diff.LowerAudit.PhysicalSharp F ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.SameDiagonal ε F) ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Main.IndependentReadings ε F K) ∧
      (∀ ε p θ : ℝ, 0 < ε → 0 < p → 0 < θ → Helmholtz.Main.FixedReadings ε p θ F K) ∧
      (∀ S : Set Medium, Helmholtz.Interfaces.SimpleFamily S →
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ) := by
  obtain ⟨F,hF,unique,geometry,simple,sharp⟩ :=
    theorem_1_2_physical shortening tube composition c hankel poisson expvol fixedJacobi direct trace
  obtain ⟨J,hJ,est,_,fail⟩ := section_six_b10 lee shortening tube composition c hG lq leftQ
    hQ ht g speed lap spec hankel poisson w weyl pde loc ps left localLeft unit infty support
    law basis cal
  obtain ⟨critical,detector⟩ := fail F hF
  obtain ⟨R,p,z,f,t,l⟩ := (physical_rules hG lq leftQ hQ ht g).reduce
  let o : CoreOptics := ⟨Peano.linearPeano,shortening,tube,composition⟩
  have paper : Helmholtz.Main.Paper F :=
    ⟨hF,unique,Helmholtz.Main.nontrapping_part o c (Source.BesselFlux.normalization c)
      p z f t l speed lap spec hankel hF,simple,critical⟩
  obtain ⟨K,hK⟩ := Helmholtz.Main.Angular.angular_kernel c hF
  have linked := Manuscript.link_lenses paper hK J (fun k hk => (hJ k hk).2) est
  have u := Helmholtz.Main.assemble (paper.section_one c o) hK linked
  have rows := Block41.Rows41.direct shortening tube composition c p z f t l speed lap spec hankel poisson
  exact ⟨F,K,u,geometry,sharp,detector,fun ε he => u.same_readings (detector ε he),
    fun _ _ _ he hp ht => u.fixed_readings he hp ht,
    fun S hs => rows S (Or.inl (Block41.simple_family hs))⟩

#print axioms joint_readings_b10
end Helmholtz.Instability.P1HS.Cone
end
