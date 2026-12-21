# Mathematical review of Theorem 1.1 and Sections 2–4

**Scope.** This review covers 17 of the 34 manuscript entries. The line numbers refer to the manuscript used to prepare the index. The review compares hypotheses, conclusions and quantifier order in the Lean source. The kernel audit and build results are separate records.

**Finding.** The direct proof of Theorem 1.1 and Proposition 4.1 has explicit analytic inputs. Its conclusion is conditional. The proof constructs the frequency estimates and transfers them to the physical data. It does not require a prior proof of the main theorems. Matching the remaining analytic inputs to a common realization of the external results is still open.

## Which declarations carry the argument?

The original index includes `Paper.physical_nontrapping` and `Paper.physical_blocks`. The parameter `Paper F` already contains a `nontrapping` field with stability estimates. Counting those projections as independent proofs would obscure the main dependency.

| Source module | What the proof supplies | What remains as input |
|---|---|---|
| `StabilityAndBlock` | `Helmholtz.Main.stability_and_block` proves `PhysicalStability ∧ Block41.Proposition41`. It constructs a common forward map, uses uniqueness on singletons and calls the direct annulus estimate. | Optical and scattering inputs, five calculus premises for the same quantizer, wave and spectral facts, a Hankel profile and Poisson regularity. |
| `FamilyAcceptance` | `stability_from_euclidean` uses `Rules.reduce` to obtain those five calculus premises. `SectionThree.closure_from_family` derives the enlarged cut estimates, the joint continuation results and the measured estimates. | The stability proof takes `Fixed.Euclidean.Rules Q`. Its fields include `Spectral` and `LocalCalculus`. The separate continuation proof needs no such calculus. |
| `BandsMain`, `PhysicalLocal`, `FromCalculus` | In the extended source, `physical_six` derives the spectral expansion and ordered formula. `physical_rules` obtains the local calculus from the latter. `Helmholtz.Main.stability_from_calculus` uses these results in the preceding proof. | The ordinary quantization identities, product and adjoint bounds, lower bound and scalar integral formula listed below. |

The last row applies only to a candidate whose module list and audit include the three additional sources. The earlier 3,572-module audit alone cannot certify this extension.

## Theorem 1.1 and Proposition 4.1

### The physical family and the data

The manuscript assumes a family with a common lower bound, upper bound and one common regularity bound. Every element of its C¹ closure must be nontrapping. `Medium` carries a continuous positive coefficient equal to one for `‖x‖ ≥ 1`, with almost-everywhere identities for both contrast representatives. `SectionTwo.closure_iff` identifies the limit set by C¹ convergence. `Nontrapping` quantifies over every unit-speed geodesic and compact set, with escape in both time directions.

The two branches of `PhysicalStability` use `FullC11` and `PlaneH52`. The first bounds the sum of the contrast, gradient and gradient Lipschitz constants. The second requires integrability of the Fourier energy and bounds its square root. `family_c11` permits a change from $M$ to $5M$ in the reverse conversion. This change is uniform over the family. `physical_errors` identifies the squared-integral norm and shows that the supremum is attained on the closed unit disk.

The far-field norm uses arc length on the product of the two circles. The synthesis operator uses the manuscript's normalized direction measure. `PaperRates.finite` supplies boundedness on each positive half-line. `FiniteData.band` uses that bound before extracting a pointwise inequality from the real supremum. This step matters because a real supremum alone gives no such guarantee for an unbounded image.

### Rate comparison, lines 184–214

Write $L=\log(e+1/\delta)$ and $Q=K+L/\log(e+L/K)$, with $\delta>0$. In the following table, $D=\delta$ on the fixed band and $D=e^{\sigma(\kappa-k_-)}\delta$ on the moving band.

| Family | Energy bound up to a constant | Uniform bound up to a constant |
|---|---|---|
| $C^{1,1}$ | $D+Q^{-2}$ | $D^{4/5}+Q^{-2}$ |
| $H^{5/2}$ | $D+Q^{-5/2}$ | $D^{3/4}+Q^{-3/2}$ |

`UniformRates.fixed` chooses its positive constant after $0<k_-<K_{*}$. The moving version also fixes $0<\alpha<1$ and chooses a positive exponent and constant. Both choices precede the two media, their separately supplied forward representatives, $K\ge K_{*}$ and the error tolerance. The moving lower endpoint satisfies $k_-\le\kappa\le\alpha K$. The radius always uses the original tolerance. The two calls to `one_map` in the stability and block arguments may use different representatives. Uniqueness on the positive axis justifies both transfers.

### Frequency block, lines 755–767

`Block41.Proposition41` fixes a family and a smooth radial multiplier supported in the open annulus of radii 1/2 and 4, equal to one between 1 and 2. `Block41.Uniform` selects the multiplier operator and positive $a<b,C,d,L$ before any forward representative, pair of media or scale $0<h<d$. It also proves square integrability of the error on the window. The first term is

$$
C\sqrt h\left(h\int_{a/h}^{b/h} e(k)^2\,dk\right)^{1/2}.
$$

The second term has the same outer factor and contains the quarter-order Fourier quantity at $L/h$ plus the negative half-order norm. `SymbolOf` multiplies by the radial symbol evaluated at $2\pi h\xi$, accounting for the cycles-per-unit Fourier convention. `Rows41.direct` constructs the radial blocks for both priors. `Annulus.general` uses three dilations and enlarges the frequency window. An isolated invocation of `general` would still require `RadialBlocks`.

## Entry-by-entry comparison

The entries below identify the hypotheses that matter when using the indexed declarations. Names are shortened where the source module or enclosing structure identifies them.

| Manuscript | Lean evidence and scope |
|---|---|
| Lemma 2.1 and Appendix A, 396–404 | `lemma_2_1_family` gives compactness, `CompleteFlow` and a local potential at each nontrapping limit. `CompleteFlow` includes convergence on bounded time intervals with varying initial data. `LocalPotential` chooses a smooth potential, a neighborhood and a positive Hessian bound for each radius greater than one. The external shortening theorem has a maximality condition described below. |
| Lemma 2.2, 436–443 | `lemma_2_2_family` gives one positive smoothing range for the enlarged family. `AllCuts` fixes the disk radius above 3/2, chooses the operators and then takes any positive frequency floor. `BoundedCuts` gives the respective rates $C/k$ and $C/\sqrt k$. The probability measure used by the stencil must be supported almost everywhere in the unit disk. |
| Lemma 2.3, 533–536 | `lemma_2_3_measured` separates existence of near-field data for C¹ media from comparison for any valid near-field data. The comparison constant precedes the family and representative. For each $1<a<b$ and real $L>0$, the angular tail bound applies to every integer with $\lvert j\rvert>ak$ and every source point in the closed unit disk. |
| Lemma 3.1, 573–582 | `Joint` chooses the growth constant and exponential type before the medium and harmonic datum. `FullLift` takes square-integrable harmonic data on the radius-seven disk. `EntireFamily` gives recovery almost everywhere at zero, the equation on the radius-six disk and the cubic growth factor. `JetEntire` supplies complex differentiability of the joint weak derivative data through order two. |
| Lemma 3.2, 627–635 | `SectionThree.physical` selects one cut operator system for the enlarged family. `OperatorApproximation` chooses constants for fixed band fraction and positive floor before $K,N,k$ and the medium. For $N\ge\max(1,16K)$ and $k\in[\alpha K,K]$, the same density has the exponential cost and exponentially small weak H² error on the radius-17/16 disk. |
| Proposition 3.3, 673–679 | `MeasuredBand` and `FourierBallBound` retain the mean over the actual interval, the threshold $N\ge C_0 K$, radius $cN$ and the decaying factor multiplying the negative half-order norm. The cost uses $N\log(e+N/K)$. The three constants precede the representative and the two media. |
| Corollary 3.1, 735–741 | The second conjunct of `MeasuredBand` fixes $J>1$ and three positive constants before the data. The assumptions are the mean bound and $JK\le Q$. The conclusion uses radius $2cQ$ and a separate exponent $c'>0$. |
| Lemma 4.2, 800–806 | `physical_propagation` chooses a flow before both cutoffs and all time schedules. `Cutoff` allows spatial multiplication at either end. `separatedAt` enlarges both supports and the energy set. `PropagationBounds` gives the global $h^{-2}$ bound and every local spatial derivative order with arbitrary powers of $h$. `lemma_4_2_complex` uses a support weight with the same support as the complex cutoff. |
| Lemma 4.3, 909–917 | `LocalClocks` fixes a positive disk radius with twice that radius below the enclosing size. It chooses the energy window and a real even plateau before the derivative and remainder orders. `TimeInput` and `RealOrder` distinguish the local kernel error from the weighted exterior tail. |
| Lemma 4.4, 971–985 | `lemma_4_4_complex` imposes the angular condition at a common spatial point. It chooses a positive time threshold before the short cutoff and input symbols. `Conclusion` includes the coarea identity, compact support, derivative bounds and `ShortInput`, which gives the uniform bound and the remainder for each $0<\nu<1$. |
| Lemma 4.5, 1042–1048 | `FullDiskRows.normalized` uses the same constant for the original and smoothed fields for every $a\le hk\le b$, including $a=b>0$. It requires the same operator system for both. |
| Lemma 4.6, 1086–1094 | `PrescribedBand` takes the energy band before the support radii and cutoff pairs. `RawEstimate` recovers weighted and unweighted rows, bounds both weighted maps by $Ch$ and bounds the sum of the Gram and long-operator norms. `Unweighted.literal` accounts for the direction measure. |
| Lemma 4.7, 1111–1119 | `PaperAt` chooses the medium and symbol radii before the point in a compact set away from zero momentum. The estimate constants may depend on the symbols and spatial cutoff. `PaperTest` requires a real test signal with finite quarter-order energy supported in the closed radius-5/4 disk. `PaperEstimate` uses the original rows for the error and the smoothed coefficients for the divided input. |
| Lemma 4.8, 1211–1220 | `PaperLongFamily` permits a pinned reference medium. It gives one finite plan, a common positive gap and a compact frequency cutoff away from zero. Positivity covers the closed radius-3/2 disk and the prescribed annulus. The order and frequency localization estimates use the same plan. |
| Lemma 4.9, 1253–1265 | `uniform_kernel_iteration` assumes the dilation identity, boundedness and approximation by kernels with distributional support in the ordered region. These are the lemma's hypotheses. The pairwise strict gap on the compact disk gives the oscillation condition. `scales` includes 1 even at depth zero. The main constant precedes the real remainder order. The maximizing scale witnesses the finite maximum. |

## Remaining mathematical inputs

The review treats cited external theorems as valid. An application still needs the exact hypotheses and conclusions of the named interface. The following checks distinguish paper-specific steps from ordinary analytic inputs.

1. **Curve shortening and composition.** `CoreOptics` obtains its Peano field from `linearPeano`. `SurfaceTheorem` requires a constant-speed parametrization on a smooth conformal plane with a Euclidean end, allowing tangential velocity. Its `Maximal` field requires a bounded finite-time evolution to shrink in diameter. `SignedCollar` requires a defining function with a transverse spatial derivative along the evolving curve. `SmoothComposition` gives $H^{5/2}$ membership for a smooth scalar composition vanishing at zero. A citation for local existence alone would leave the maximality requirement open. These inputs contain no uniform convex potential for the medium family.
2. **Scattering normalization.** `ClassicalFacts Y` bundles Nicholson's identity, differential and recurrence relations, Graf's formula, the free Green solution, interior Poisson estimates, outgoing normalization, exterior modes, disk extension and multiplication, Green identities and uniqueness. The same radial profile must realize the free limiting absorption statement and admit a smooth amplitude in the inverse argument as required by `HankelProfile`. The flux normalization is derived by `BesselFlux.normalization`. `fixed_from_poisson` uses the separate continuous-source regularity premise `PoissonRegularity`. The choice of a compatible profile and all its witnesses remains external.
3. **Ordinary calculus.** `Fixed.Left`, `Linear`, `WeakFourier`, `BinaryTaylor` and `Positive` must describe one quantizer. The product bound uses derivatives through $j+r+8$ for each $r\le n$, and the adjoint bound uses $j+2n+8$. The base integer $j$ precedes all orders. The constants must work for all symbols satisfying those finite seminorm bounds and every $0<\varepsilon\le1$. An unspecified asymptotic expansion for a fixed pair of symbols would not suffice. `Positive` requires the lower bound proportional to $\varepsilon\lVert u\rVert^2$ with a uniform finite jet bound. `ScalarGreen` requires a single measure and weight for a given test function and order, simultaneously for every polynomial power and each derivative order below the prescribed order. These precise uniformity and compatibility requirements remain the main external application check.
4. **Spectral and local PDE inputs.** The stability entry also takes `Terminal.FiniteSpeed`, `FreeLAP` and `PositiveSpectralTheorem`. For the separate kernel statements, `DiskScale.physical_interior` uses `LaplaceInterior` and `LocalEmbedding` to obtain `Interior` and `Homogeneous`. `Smoothing` and uniqueness of positive-energy trajectories for each limiting field are explicit hypotheses of the standalone propagation lemma. The family application must supply those properties.
5. **Joint observations.** The proof of `common_observation` constructs the experiment together with the clock, row, Gram, long-time and test estimates. Its inputs include `TwoOrders`, which `HankelJets.two_orders` derives from relations, outgoing normalization and the profile. The signed smoothing stencil averages symmetric translations at two radii with coefficients $4/3$ and $-1/3$. The symmetry cancels first moments, and $4(1/2)^2-1=0$ cancels second moments. This explains why a positive base measure can generate the signed smoothing in the manuscript.

An audit of the direct entry should report which of these interfaces are supplied by proofs and which remain parameters. A successful axiom check does not establish that all external parameters have compatible witnesses.
