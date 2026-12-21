import Concrete21
import CommonScale21
import RawModuli
import PeakSix
import CompactInterior

/-! Explicit conclusions for the same physical forward map, its angular
kernel and the common left quantization. The extra coefficient and peak
conclusions are downstream consequences of the main estimates. -/
noncomputable section
open MeasureTheory Set Filter
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.PhysicalPrior
open Helmholtz.Concentration.Shortening.Rounding.Coarse

namespace Helmholtz.Simple.Diff.LowerAudit.Coefficients
open scoped ENNReal
open Helmholtz.P1S5Flow

def RawBounds : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ) (α r : ℝ), 0 < α → α ≤ 1 →
      5 ≤ (l:ℝ)+α → 0 < r → r ≤ η →
      ∀ D d : ℝ, 0 < D → 0 < d →
      let m := (l:ℝ)+α
      ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      ∀ G : Forward, ForwardProblem (smallClass l α r) G →
        bounds l α r 2 G K δ D
          (a*psi2 m K δ (effectiveRadius K δ)) (C*psi2 m K δ (effectiveRadius K δ))
          (a*psi2 m K δ K) (C*psi2 m K δ K) ∧
        bounds l α r ∞ G K δ D
          (a*psiInf m K δ (effectiveRadius K δ)) (C*psiInf m K δ (effectiveRadius K δ))
          (a*psiInf m K δ K) (C*psiInf m K δ K)

end Helmholtz.Simple.Diff.LowerAudit.Coefficients

namespace Helmholtz.Main
open Helmholtz.Critical Helmholtz.Critical.WFC0
open Helmholtz.Instability.P1HS
open Angular
open scoped Real
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def SamePeaks (F : Forward) (L : KernelFamily) : Prop :=
  ∀ {ε : ℝ} (x : Pair ε) {I : Set ℝ}, IsCompact I → ∀ pos : I ⊆ Ioi 0,
    ∀ {t : ℝ} (ht : t ∈ I),
    maximum (err F x) I = err F x t ↔
      (∀ G H : Forward, ForwardProblem {x.val.1} G → ForwardProblem {x.val.2} H →
        IsGreatest (observedError G H x.val.1 x.val.2 '' I) (err F x t) ∧
          observedError G H x.val.1 x.val.2 t = err F x t) ∧
      (∀ {ι : Type} (e : Angular.Frequency → HilbertBasis ι ℂ (Waves arc)),
        IsGreatest (peakMatrix L x e '' {k : Angular.Frequency | k.val ∈ I}) (err F x t) ∧
          peakMatrix L x e ⟨t,pos ht⟩ = err F x t)

def UniformCalculus (Q : Quantizer) : Prop :=
  ∀ (A : Set Medium) (l u M : ℝ), 0 < l →
    (∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) →
    (∀ m ∈ limits A l u, Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping m) →
    0 ≤ M → ((∀ n ∈ A, RealC11 M n) ∨ (∀ n ∈ A, PlaneH52 M n)) →
    Evaluation.CommonScale A Arc.stencilLaw Q

theorem MeasuredFamilies.calculus {Y : Radial.Profile} {F : Forward} {Q : Quantizer}
    (m : MeasuredFamilies Y F Q) (left : Fixed.Left Q) : UniformCalculus Q := by
  intro A l u M hl hu hn hM hp
  have joint := (m A l u M hl hu hn hM hp).2 ∅ isCompact_empty (by simp)
  exact joint.common_scale left

end Helmholtz.Main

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
theorem joint_concrete_21 {R : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) {r j : ℕ}
    (hG : SimpleGreen)
    (hR : WeakFourier R r) (ht : BinaryTaylor R j) (g : TestGarding)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP H) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (H 0) V) (poisson : HourD.B8.PoissonRegularity)
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)

    (pde : PhysicalPropagation.CompactTheory)
    (loc : Localization A)
    (ps : Pseudolocal A)
    (ordinary : OffWindow.OrdinaryLeft)
    (localLeft : OffWindow.LeftLocal A)
    (unit : OffWindow.UnitCutoff A)
    (infty : OffWindow.InfinityPrinciple A)
    (support : OffWindow.WeylSupport A)
    (law : Surface.AreaFormula ν) (basis : Surface.HarmonicBasis ν)
    (interior : LaplaceInterior) (embedding : LocalEmbedding)
    (packets : EuclideanPackets A) (diskFront : DiskWavefront A)
    (functionalCalculus : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ}
      {U : Set ℂ} {a : ℝ} {f : ℂ → Triple} (p : Transfer ν M a U f),
      IsConformal f U → (∀ x ∈ phaseOpen M U, 0 < chartEnergy f x) →
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        ParametricMultiplier basis.chart k (chartEnergy f) (calculus A p basis.chart k))
    (compositionRule : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ}
      {U : Set ℂ} {a : ℝ} {f : ℂ → Triple} (p : Transfer ν M a U f),
      IsConformal f U → (∀ x ∈ phaseOpen M U, 0 < chartEnergy f x) →
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        LocalRemainder A p basis.chart k)
    (egorov : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ}
      {U : Set ℂ} {a : ℝ} {f : ℂ → Triple} (p : Transfer ν M a U f),
      IsConformal f U → (∀ x ∈ phaseOpen M U, 0 < chartEnergy f x) →
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        HamiltonTransport basis.chart (chartEnergy f) (phaseOpen M U) (calculus A p basis.chart k))
    (expvol : ExpB8.ExponentialVolume) (fixedJacobi : VariationB8.FixedTimeJacobi)
    (direct : SantaloB8.DirectSantalo) (trace : MultiplicativeTrace) :
    ∃ (F : Forward) (K : Helmholtz.Main.Angular.KernelFamily) (Q : Quantizer),
      Fixed.Left Q ∧ WeakFourier Q r ∧ MeasuredFamilies H F Q ∧
      UniformCalculus Q ∧ Helmholtz.Simple.Diff.LowerAudit.Coefficients.RawBounds ∧
      Helmholtz.Main.SamePeaks F K ∧ PhysicalStability ∧ Block41.Proposition41 ∧ Helmholtz.Main.Unified F K ∧
      PhysicalFive F c hankel ∧
      Helmholtz.Simple.Diff.LowerAudit.PhysicalSharp F ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.SameDiagonal ε F) ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Main.IndependentReadings ε F K) ∧
      (∀ ε p θ : ℝ, 0 < ε → 0 < p → 0 < θ → Helmholtz.Main.FixedReadings ε p θ F K) ∧
      (∀ S : Set Medium, Helmholtz.Interfaces.SimpleFamily S →
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ) := by
  obtain ⟨F,K,Q,left,hQ,m,stab,rows,u,five,sharp,det,reads,fixed,cut⟩ :=
    concrete_results_21 lee shortening tube composition c hG hR ht g speed lap spec hankel poisson
      w weyl pde.interior loc ps ordinary localLeft unit infty support law basis interior embedding
      packets diskFront functionalCalculus compositionRule egorov expvol fixedJacobi direct trace
  refine ⟨F,K,Q,left,hQ,m,m.calculus left,
    Helmholtz.Simple.Diff.LowerAudit.Coefficients.physical_moduli c sharp,?_,
    stab,rows,u,five,sharp,det,reads,fixed,cut⟩
  intro ε x I hc hp t ht
  exact u.peak_six c x hc hp ht

#print axioms joint_concrete_21
#check joint_concrete_21
end Helmholtz.Instability.P1HS.Cone
end
