# Historical input checklist

This page records earlier statements. For full_rates_21 see the [current chart checklist](CurrentScope.md) and [exact parameters](Parameters21.md). The seven chart conditions below are derived for the newer combined entry under the stated analytic hypotheses.

# Joint input review

The seven spherical conditions in [the chart review](Surface.md) concern the instability branch. The table describes the input checklist for the joint physical statement. [JointB9](src/JointB9.lean) has its own explicit hypotheses. The historical notes below the table describe additional routes.

| Input | Category | Scope |
|---|---|---|
| LeeFlow | model | Fixed flow on Phase ℂ for the interior principle and all windows |
| SurfaceTheorem | application | Admissible surface and shortening hypotheses in the closure argument |
| SignedCollar | application | Collar orientation and regularity at the boundary |
| SmoothComposition | application | Derivative budget for both physical priors |
| ClassicalFacts.nicholson | classical | Nicholson identity for H |
| ClassicalFacts.relations | model | Same radial H as the spectral and outgoing branches |
| ClassicalFacts.recurrence | model | Signed orders in the Graf series |
| ClassicalFacts.graf | application | Expansion domain for the exterior formula |
| ClassicalFacts.green | model | Normalization of the free fundamental solution |
| ClassicalFacts.poisson | classical | Interior L² regularity used by disk estimates |
| ClassicalFacts.hankel | model | Outgoing sign and H 0 profile |
| ClassicalFacts.exterior | application | Exterior modes and uniqueness at positive frequencies |
| ClassicalFacts.extension | classical | Disk extension |
| ClassicalFacts.algebra | classical | Disk multiplication |
| ClassicalFacts.integration | classical | Green identity |
| ClassicalFacts.unique | application | Homogeneous uniqueness in the forward model |
| SimpleGreen | classical | One scalar Cauchy formula for a compact smooth function with order E almost analytic extension |
| WeakFourier R | model | Independent extension for the product theorem, possibly different finite jet order |
| BinaryTaylor | application | Single R for products and adjoints with order-independent derivative offset |
| TestGarding | classical | Lower estimate only on compact physical test symbols |
| FiniteSpeed | classical | Wave equation domain of dependence |
| FreeLAP | model | Free outgoing resolvent for H |
| PositiveSpectralTheorem | classical | Positive self-adjoint spectral calculus |
| HankelProfile | model | Same H 0 and outgoing normalization in two orders |
| PoissonRegularity | application | Global construction of the common forward map |
| WeylBounds | application | Left and right finite compositions, order-zero estimate for e,A,P,D |
| Realization | model | Plane Wigner convention and compression prior to restriction of products |
| InteriorTheory | classical | Interior ellipticity and transport along unbroken rays |
| Localization | classical | Interior equivalence of Fourier silence and Weyl wavefront |
| Pseudolocal | classical | Microsupport inclusion on compact symbols |
| OrdinaryLeft | application | Mask, composition and finite seminorm estimates |
| LeftLocal | classical | Fibre infinity, compact output, support on the disk |
| UnitCutoff | classical | Interior vanishing for symbol one near a point |
| InfinityPrinciple | classical | Ellipticity at fibre infinity and compact symbol tails |
| WeylSupport | application | Weak graph commutator under disk compression |
| AreaFormula | model | Measure on spherical patches, same ν as the basis |
| HarmonicBasis | model | Degree multiplicity, conformal equation, parity and measure preservation |
| StandardChart.ChartSymbols | application | One admissible class, compact support, core and quantization |
| StandardChart.FunctionalSymbol | application | Composition with the spectral action on the chosen harmonic chart |
| StandardChart.EllipticInverse | application | Graph inverse for the shifted positive generator |
| StandardChart.RightCut | application | Spatial cutoff applied through the actual lift and restriction |
| StandardChart.OutputCut | application | High momentum control and finite momentum complement |
| StandardChart.SupportProducts | application | Contraction and negligible separated products |
| StandardChart.Conjugation | application | Egorov for all sampled times in the same class |
| ExponentialVolume | classical | Jacobian of the exponential map for C4 conformal metrics |
| FixedTimeJacobi | classical | Normal variation with fixed time |
| DirectSantalo | application | Incoming phase measure, open time interval, angular volume |
| MultiplicativeTrace | classical | Disk trace inequality |

# Remaining mathematical assumptions

A proposition supplied as an argument does not appear in the axiom list. A field of a structure can carry the entire desired conclusion. The following checks therefore remain distinct from kernel acceptance.

## Theorem 1.1 and Proposition 4.1

The original `Paper.physical_nontrapping` uses a structure whose `nontrapping` field already supplies a stability theorem. Use `Helmholtz.Main.stability_and_block` to examine the independent argument. This theorem obtains rates from the physical family and transfers observations to separate representatives by uniqueness. Its hypotheses include a scalar Taylor estimate.

The subsequent entry `Helmholtz.Main.stability_from_euclidean` derives the Taylor estimate from the components of a common calculus. Those components include a spectral expansion and a local operator remainder. The stronger entry `Helmholtz.Main.stability_from_calculus` uses `physical_rules` to construct these components. It still requires the following inputs.

- The same quantization must satisfy linearity, the left convention, a weak Fourier representation, binary product and adjoint estimates, and the positivity bound. The finite derivative counts are part of these hypotheses. A citation to a smooth calculus without a check of those counts does not suffice.
- The scalar Cauchy–Green formula needs one weight for every allowed pole and polynomial power at a fixed extension order. The Hankel asymptotic profile must agree with the radial profile used by the forward problem.
- The geometric and PDE inputs include curve shortening, a signed collar, Sobolev composition, classical scattering facts, finite speed, a free limiting absorption statement, a spectral theorem and interior Poisson regularity. Check the domains and uniformity of each application.

For the propagation lemma, verify the limiting-flow uniqueness and smoothing hypotheses for the particular family, as well as the interior estimates used by the physical propagation argument. The physical data in Section 3 must use the same closure, stencil and frequency thresholds as the subsequent annular bounds.

## Other main results

Theorem 1.2 has separate upper and lower estimates. The lower entry `Helmholtz.Simple.Diff.LowerAudit.lower_physics` uses ClassicalFacts, PoissonRegularity, the existence of a HankelProfile, JacobiSignFormula, NormalVariationFormula, PolarJacobiFormula, SantaloIdentity and MultiplicativeTrace. The original indexed result and any strengthened variants must be checked separately.

For Theorem 1.3 and the fixed-background corollary, verify the physical realization, common observation, geometry, high-frequency estimates and low-frequency detection in the same family. A conditional bundle alone is insufficient. See the result mapping for the remaining tests at each entry.

## Joint entry for Section 1

The strengthened entry `Helmholtz.Instability.P1HS.Cone.section_one_from_calculus` uses the optical and analytic data in the earlier sections. It derives the local interior regularity input from ClassicalFacts and passes one forward map to all three branches. The proof supplies the original SectionOne structure and the uniform formulation of Proposition 4.1. Its conclusion remains conditional on the following items in addition to the inputs for Section 4.

- The operator and chart data must consistently realize the local flow, Weyl bounds, disk estimates and the spectral and area formulas on the same sphere.
- The simple-metric branch needs the Jacobi sign, normal variation, polar Jacobi and Santaló identities and a multiplicative trace estimate on the required domains.
- The local principle, localization and pseudolocal estimates must have exactly the scope used for the critical construction. Establish that their statements are independent of the paper-specific geometric construction before treating them as external results.

The raw B entry `common_paper` still has a ScalarTaylor parameter. The combined proof obtains it from the common physical calculus. The original indexed declarations retain their original signatures.

## Section 4 observation system

The entry `Helmholtz.Nontrapping.ShellGain.Measured.observation_from_calculus` constructs the common experiment, clocks and observations. It uses the Laplace interior and local embedding hypotheses. It derives the two-order Hankel estimate and Bessel normalization, and it specializes the quantization used for the spectral and local formulas. Its uniformity over the real family and its compact momentum set must be interpreted with the hypotheses in its actual type.

## Unified entry

The combined declaration `Helmholtz.Instability.P1HS.Cone.unified_from_calculus` returns the common physical observations and the annular proposition. It constructs the outgoing Hankel column, its compatibility with the profile, the compact kernel, the plane estimate, interior regularity and the Green test through the B modules. It derives the local principle from InteriorTheory, localization and the specified flow. Its spherical harmonic basis supplies the spectral data.

The exact analytic interfaces still require review. In particular, `Surface.StandardChart` quantifies over a transfer, frequencies and a microlocal class with chart symbols, functional calculus, elliptic inverse, right and output cutoffs, support products and conjugation. The existence of one class meeting these conditions is stronger than separate unnamed formulas. `OffWindow.DiskEstimates` includes left locality, unit cutoff, a principle at infinity, cut regularity and Weyl support. An independent justification for their joint use is required. These obligations are visible in the actual type or in its parameter definitions. They have not been certified as consequences of the manuscript assumptions.

The B branch `Helmholtz.Simple.Diff.LowerAudit.theorem_1_2` combines the upper estimate and the optimal examples under the same optical data. The quantities in the original 159-name index retain their original premises. The separate native seven-lemma entry uses smooth bounds, a collar, a nonempty family and a specified regularity class. Do not infer a conclusion for all simple families without checking those restrictions.

## Inputs for the common physical entry

The [combined entry](src/Integrated21.lean) realizes a left quantizer from the weak Fourier action. It transfers the Taylor formula to that quantizer, applies the tested positivity bound, and uses a common physical disk action for the local estimates. The forward operator from the Section 5 proof is passed to the Section 6 instability result and to [measured_families](src/Map21.lean). A witness of a different forward problem would not suffice.

The chart argument begins with the area formula and harmonic basis for one measure. Verify the hypotheses of the [chart reductions](Surface.md) on the chosen realization. A further proof which constructs the common class must be traced to the final entry before removing this condition from its signature. Independently, the domain, regularity, functional calculus and normalization of the Euclidean inputs must agree with the hypotheses of the physical estimates.

The rate estimate, the short action and the decay statement are returned together for one experiment. The proof of the rates passes through the block estimates of that experiment. Their simultaneous availability is stronger than proving them for independently chosen experiments. It does not establish that the later short-action and decay statements themselves were used to prove those rates.
