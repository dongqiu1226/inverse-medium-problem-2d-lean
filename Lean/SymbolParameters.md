# Exact compact test criteria

Theorem symbol_rates_21 has the full output of observed_rates_21. The three changes in its inputs are equivalences, proved in both directions for the same physical data. One implication is used to assemble the joint theorem. None of the equivalences asserts existence of a pseudodifferential calculus for a free operator A.

| Old input | Equivalent formulation | Proof |
|---|---|---|
| CompactAction | TestProducts | TestCriterion21.test_criterion |
| OrdinaryComposition | TestComposition together with ResidualIdeal | CompositionTests21.composition_criterion |
| CompactEgorov | TestEgorov | WaveTests21.egorov_criterion |

All three proofs belong to the namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass. The module prefix in the table indicates a source file.

* TestProducts tests a compact spectral profile on a single packed symbol. For an open set of phase points where the symbol vanishes, the product has a locally vanishing representative. If both factors are locally one, there is a local unit representative. The calculation uses the same chart, scale, and frequency samples. The reduction uses the sampled norm estimate and stabilization of the rapid remainder under a bounded multiplier.
* TestComposition concerns two compact operands with a finite local identity cover. The residual ideal expresses stability under multiplication on both sides. Its necessity follows by testing first a residual with empty microsupport, then a common plateau and its perturbation by the residual. Sufficiency follows by subtracting the two representatives. GraphCriterion21 recovers bounded two-sided graph operators by a norm-convergent double series over degrees. The estimate uses matrix decay at order 2l+4 for graph order l. No rank factor is lost.
* TestEgorov uses the microsupport of the exact input. A larger chosen carrier is not required to have trapped or admissible trajectories. WaveIdeal21 proves preservation of the remainder with its original constants even for frequency-dependent times. The selected representative has exactly the original microsupport. One still needs the ordinary compact-flowout theorem with a full smoothing remainder.

## Exact statement

```lean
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
theorem symbol_rates_21 {R : Quantizer}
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
        TestProducts A p basis.chart k)
    (finiteComposition : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ}
      {U : Set ℂ} {a : ℝ} {f : ℂ → Triple} (p : Transfer ν M a U f),
      IsConformal f U → (∀ x ∈ phaseOpen M U, 0 < chartEnergy f x) →
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        TestComposition A p basis.chart k ∧ ResidualIdeal A p basis.chart k)
    (transport : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ}
      {U : Set ℂ} {a : ℝ} {f : ℂ → Triple} (p : Transfer ν M a U f),
      IsConformal f U → (∀ x ∈ phaseOpen M U, 0 < chartEnergy f x) →
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        TestEgorov A p basis.chart k)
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
      BothSamples ∧ WindowAudit.uniformSharp F ∧ WindowAudit.exactData F ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.SameDiagonal ε F) ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Main.IndependentReadings ε F K) ∧
      (∀ ε p θ : ℝ, 0 < ε → 0 < p → 0 < θ → Helmholtz.Main.FixedReadings ε p θ F K) ∧
      (∀ S : Set Medium, Helmholtz.Interfaces.SimpleFamily S →
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ)
```
