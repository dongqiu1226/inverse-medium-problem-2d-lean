# Parameters of the combined rate theorem

The statement below follows the order in [FullRates21](src/FullRates21.lean). The [input manifest](FullRatesInputs.tsv) fixes the version of the module and its six direct imports.

| Inputs | Scope and use |
|---|---|
| lee | LeeFlow on phase space, with its quantifiers for short and complete trajectories. |
| shortening, tube, composition | Smooth curve shortening, a signed collar and Sobolev composition on open ranges. Subsequent arguments treat rough limits, a common subsequence and the two priors. |
| c | ClassicalFacts for the radial profile H, including the free Green kernel, Hankel and Graf identities, exterior modes, local regularity, continuation and uniqueness. |
| hG, hR, ht, g | The scalar almost analytic representation, left quantization on Schwartz tests, finite derivative expansions for products and adjoints, and sharp Gårding for nonnegative compactly supported symbols. The inputs hR and ht share R. The orders r and j are fixed before the output Q is chosen. |
| speed, lap, spec, hankel, poisson | Finite speed, free limiting absorption, a positive spectral representation, the profile at H 0 and Poisson regularity. |
| w, weyl | Weyl estimates and a Schwartz realization with the same e, A, P and D. The disk action A uses the Weyl convention. Section 4 uses the left quantizer Q on its own space. |
| pde | The whole-plane propagation input. The proof applies pde.compact to c.poisson to treat the localized problem. |
| loc, ps, ordinary, localLeft, infty, support | Localization on the disk, pseudolocality, ordinary left quantization, left localization, the principle at infinity and Weyl support. The inputs involving A share the disk action above. |
| law, basis | The area formula and spherical harmonic basis use the same measure ν. The three spherical inputs refer to basis.chart. |
| interior, embedding | Interior elliptic regularity gains two derivatives. The planar local embedding keeps a strict difference of orders. |
| coherent, samples, exterior | Coherent estimates, local Fourier tests and exterior momentum control for A. The proof converts them into the required packets and disk wavefront statement. |
| compactProfile, finiteComposition, transport | For each transfer, conformal map, positive chart energy and common sequence k, these specify compact spectral action, the composition remainder under a finite identity cover and all-order Egorov estimates on a compact flow tube. Each k n is at least one. Its reciprocal decreases strictly to zero. |
| expvol, fixedJacobi, direct, trace | Exponential volume, Jacobi fields at a fixed time, the direct Santaló formula and a multiplicative trace estimate. |

## Which hypotheses are still present?

Compared with compact_results_21, the proof obtains smooth dependence, the cutoff error and the unit cutoff by applying smooth_dependence, residual_cut and unmask_unit. The auxiliary proof in SpectralGap21 is an independent check of the cutoff construction. The combined entry uses CutFromAction.

The same witnesses F, K and Q appear throughout the conclusion. The physical assertion is obtained from u.sectionOne.results.physical, and m supplies the stability and limit-ray statements. The common maximizing frequency is chosen before the two arbitrary physical representatives. In argument order the pointwise triples are (2, 4/5, 2) and (5/2, 3/4, 3/2).

The separate [first theorem](src/Standalone21.lean) uses its own list of inputs. The combined result makes no second application of this theorem. The explicit analytic and geometric hypotheses above survive logical axiom checks. In particular, the compact transport hypothesis requires the indicated remainder at every order.

## Source declaration and surrounding variables

The excerpt preserves the source context. Section variables that are absent from the elaborated theorem can be identified by consulting its archived type.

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
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ)
```
