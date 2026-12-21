# LocalRates21 and comparison with the main entry

Use Helmholtz.Instability.P1HS.Cone.local_rates_21. The original input version is observed_rates_21. The ambient fields, physical forward problem, angular kernel, priors, spectral basis and Euclidean quantizer are the same. Parameters21.md lists the inputs common to the two theorems.

## Additional statements

BothLimits adds a conclusion on each of the two original prior classes. For every k > 0 there are constants C and D before the media, sample set and representative choices. Let J be contained in [k,∞) and dense in this half-line. The physical pair producing the error e(t) may depend on t. Then e(J) is bounded above. Its supremum equals the supremum for the common forward problem on the half-line. The L² bound uses this supremum linearly and the uniform bound uses the exponent 4/5 or 3/4 according to the branch. The proof avoids an attainment claim on a noncompact set. For 0 ≤ x < y, zero errors on any subset dense in (x,y) imply equality of the two media. This requires neither measurability of the representative choice nor access to frequency zero. A finite grid on a nondegenerate interval is outside the hypothesis.

BothSamples concerns fixed and moving compact frequency windows. The preceding bounds share their original exponents and constants with the full-window statement. The argument compares physical values at each sample by uniqueness and extends the bound by continuity. The failure statements in the critical regime have their own quantifiers and their own medium class.

## Local calculus

- TestProducts replaces CompactAction by test_criterion. TestEgorov replaces CompactEgorov by egorov_criterion. The time-dependent statement concerns the actual microsupport of the test. Details are in SymbolParameters.md.
- MaskProducts requires two products with a single compact real cutoff. On one side this cutoff is identically one near the microsupport of the operand. On the other side the operand is identically one on a fixed neighborhood of the cutoff support for all sufficiently large sequence indices. The estimate in either order is a two-sided semiclassical graph remainder to every order.
- MaskAssembly21.mask_criterion proves equivalence of OrdinaryComposition with MaskProducts and ResidualIdeal. The compact support is split by LocalPartition21.test_induction. At a union of open sets U and V, choose a smooth plateau inside U equal to one on the part of the support outside V. Multiplication by the plateau and its complement gives two terms with the same original spatial cutoff. Patchwise representations may differ. The residual ideal handles their differences. Finally insert a plateau T supported inside the local identity region for B. The identity U(I−B) = U(I−T) − U(I−T)B + U T(I−B) yields the full estimate. No family of uniform constants over all coverings is needed.
- KernelPowers21.ideal_of_powers gives a separate sufficient condition for ResidualIdeal. It uses the powers of 1 minus the two sphere Laplacians on the kernel. This condition is not an extra parameter of local_rates_21. A chart kernel with smooth spatial cutoffs and a uniformly compact symbol has polynomial growth at each fixed differential order by differentiation of its oscillatory integral. On the two-sphere a harmonic of degree i has eigenvalue i(i+1) for the nonnegative Laplacian. Moving the derivatives onto the two probes gives the factor 1+i(i+1)+j(j+1). The resulting kernel has bounded operator norm by its Hilbert–Schmidt norm. This last identification of the differentiated physical kernels is a paper argument. The implications from KernelPowers through TestGrowth to ResidualIdeal are Lean proofs. The independent physical calculation is recorded in B11ForA/RecoveryB/Six/MaskPhysical.md.

## Precise quantifiers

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
theorem local_rates_21 {R : Quantizer}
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
        MaskProducts A p basis.chart k ∧ ResidualIdeal A p basis.chart k)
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
      BothSamples ∧ BothLimits ∧ WindowAudit.uniformSharp F ∧ WindowAudit.exactData F ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.SameDiagonal ε F) ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Main.IndependentReadings ε F K) ∧
      (∀ ε p θ : ℝ, 0 < ε → 0 < p → 0 < θ → Helmholtz.Main.FixedReadings ε p θ F K) ∧
      (∀ S : Set Medium, Helmholtz.Interfaces.SimpleFamily S →
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ)
```
