# External mathematical inputs

This register groups the classical results used in the argument. The project accepts cited results under their stated hypotheses. Each application still needs a match of domains, regularity, normalizations and parameter dependence. A reference to a general method does not establish the uniform estimate for this paper.

The second column gives manuscript bibliography keys, manuscript line numbers or Lean search terms. These are pointers for review. The actual declarations and their parameters are recorded in the type audit. The last column identifies what to check when following the proof, including steps already present in the source.

| Mathematical input | Reference or search term | Paper results | Application checks |
|---|---|---|---|
| Embedded curve shortening on surfaces and evolution of geodesic curvature | Grayson, Gage, line 2729. See `SurfaceTheorem` and `SignedCollar`. | 2.1, Appendix A | Continuation of the flow, collar construction and a common lower convexity bound on the low-regularity closure. |
| ODE existence, uniqueness and smooth parameter dependence, contraction mapping and implicit function theorems | `LinearPeano`, `PathOmega`, `SmoothInitialValue` | 2.1, B.2, 5.9 | A common threshold, confinement to the disk, minimality and parameter regularity. Smooth dependence by itself does not supply the full affine disk argument. |
| Green identities, Rellich uniqueness, outgoing well-posedness and Fredholm theory | `ClassicalGreen`, `HomogeneousUnique`, `FreeExtension` | 2.2, 5.1, 6.2–6.3 | Same free kernel, domain, flux convention and physical total field. |
| Nontrapping resolvent estimates in the applicable regularity class | GSW at line 446 gives context for C¹,¹ coefficients. See `WeakGPS`. | 2.2, 6.3 | Regularity, radiation condition, dependence of constants and uniformity in the family and smoothing parameter. |
| Graf addition formula, plane wave expansion and Bessel order bounds | DLMF §§10.23, 10.12 and 10.14.4, lines 515 and 529 | 2.3, 3.2, 5.1 | Separation of radii, angular indexing, truncation errors and normalization. |
| Nicholson identity and Macdonald integral for K₀ | DLMF 10.9.30 and 10.32.9. See `Nicholson`. | 2.3 | Positive real arguments, convergence and identification with the Hankel kernel used by the forward problem. |
| Small- and large-argument asymptotics for K₀ and positive-real-axis Hankel asymptotics | DLMF §§10.30, 10.40 and 10.17, lines 553, 557 and 1508 | 2.3, 5.2, 5.8, 6.3 | Kernel derivatives, far-field coefficient, scaling and uniform remainder bounds. |
| Interior elliptic regularity, Sobolev extension, embedding and smooth composition | `DiskExtension`, `PoissonInteriorL2`, `HolderEmbedding`, `SmoothComposition` | 3.1–3.2, Appendix A | Weak solutions, cutoff equations, endpoint regularity and exponential type. |
| Fourier inversion, Plancherel, circle Parseval and convolution identities | `ExternalBridge`, `CircleParseval`, `AxisPlancherel` | 2.3, Sections 3–5, Appendix B | Angular measure, orientation, complex conjugation and Fourier constants. |
| Maximum modulus, removal of zeros of entire functions and interpolation | `DiskMaximum`, `RootDivision`, `DiskAlgebra` | 3.1–3.3 | Nodes, continuity in frequency, truncation cost and the radius Q. |
| Self-adjoint spectral theorem, Stone formula and Duhamel formula | Section 4, `PositiveSpectralTheorem`, `FiniteSpeed`, `FreeLAP` | 4.2–4.6 | Operator domains, time cutoff and identification of the spectral density with the measurement map. |
| Weyl composition, L² boundedness, sharp Gårding inequality and smooth functional calculus | Z, Chapters 4, 8 and 14, lines 814, 821 and 2538 | 4.2–4.4, 6.3 | Variable-coefficient commutators, derivative costs of symbol seminorms and the exponent independent of J. Check the specific quantization convention before transferring a formula. |
| Propagation of singularities, elliptic regularity and Egorov theorem to all orders | Z, Chapters 8, 11, 12 and 14, lines 2329 and 2420 | 6.2 | Half-period phases, visit ordering, off-axis remainders and cancellation of odd orders. |
| Jacobi equation, geodesic polar coordinates and Santaló formula | `SantaloFormula`, `EntranceLaw`, `PolarLaw`, `SantaloIdentity` | 5.2–5.7 | Enlarged disk, null grazing set, arc length change of variables and uniform geometric constants. |
| Mukhometov stability for conformal metrics | Mukh and TZ, line 1560 | 5.3 | Metric assumptions, physical distance and the factor 2π in the comparison. |
| Ray transform injectivity and normal-operator theory | IKL and KMS at line 1626 give finite-regularity background. See the family and disk statements for Lemma 5.5. | 5.5, 5.7 | Kernel remainders, limiting regularity and uniform stability in the negative half-order norm. |
| Morse lemma, Fresnel integrals and stationary and nonstationary phase estimates | Lemma 5.6, `FinitePhase` | 5.6–5.7 | Finite derivative bounds, uniform arc covering, degenerate angles and both quadratic error terms. |
| Scattering unitarity, reciprocity and Hilbert–Schmidt operator identities | Section 6, `WFC1Reciprocity`, `generator_63` | 6.2–6.3 | Differentiability of the same scattering operator, measurement normalization and control at the two scales. |

## Reading a conditional declaration

A field such as `ClassicalFacts` can bundle several inputs. Read the field definitions as well as the theorem header. The optical, spectral and scattering arguments also use intermediate structures that may include paper-specific estimates. For each such structure, locate its construction from the paper hypotheses before treating the corresponding paper result as complete. The [proof correspondence](Mapping.md) identifies these obligations by result.

## Applying the external results in the physical entry

| Named input | Use and remaining compatibility check |
|---|---|
| SurfaceTheorem, SignedCollar, SmoothComposition | The shortening and limiting arguments use a common orientation and uniform derivative budgets. |
| ClassicalFacts, HankelProfile, PoissonRegularity | Check the radial profile, exterior normalization and physical representative used in all three branches. |
| SimpleGreen, WeakFourier, BinaryTaylor, TestGarding | The physical left action determines the tested operators. The Taylor budget and positivity rule must apply to this action. |
| FiniteSpeed, FreeLAP, PositiveSpectralTheorem | Use the same propagation normalization, the prescribed free spectral data and the required positivity interval. |
| LaplaceInterior and LocalEmbedding | Apply the interior estimate and embedding on the nested measurement disks. |
| WeylBounds, SchwartzDisk.Realization and InteriorTheory | Verify the common plane action before transferring localization, cutoff, pseudolocality and support estimates to the disk. |
| AreaFormula and HarmonicBasis | The measure in the transfer, spectral resolution and the parity argument must coincide. |
| ResolventProduct, SeparatedDerivative and SpatialTail | Check the shifted spectral product, one right derivative and the spatial separation for the same admissible class. |
| ExponentialVolume, FixedTimeJacobi, DirectSantalo, MultiplicativeTrace | The Section 5 proof requires a common family, time parameter, phase measure and trace convention. |

These names identify hypotheses in the corresponding signatures. They do not automatically classify every bundled application premise as an independent external theorem.
