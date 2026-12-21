# Additional checks of the physical statements

## Direct theorem

The entry Helmholtz.Main.theorem_1_1_direct in Standalone21 returns the forward map, quantizer, simultaneous measurements, IncreasingStability, PhysicalStability and the block estimate. Its statement does not require the Section 5 geometric reconstruction or the Section 6 disk and sphere calculus. The proof shares auxiliary results with other sections. Its import of RawModuli provides the two coefficient norm identifications. It uses the raw L² and L∞ norms of the actual difference in both fixed and moving windows. The moving window is nonempty since its right edge satisfies κ ≤ αK < K. At a nonempty compact set of positive frequencies the continuous mismatch has a maximum. The selection of a maximizing frequency t precedes the two independent choices of physical representatives. Uniqueness at positive frequencies transfers the values and the maximum to every such pair of representatives.

The direct estimate uses the named mathematical arguments SurfaceTheorem, SignedCollar, SmoothComposition, ClassicalFacts, SimpleGreen, WeakFourier, BinaryTaylor, TestGarding, FiniteSpeed, FreeLAP, PositiveSpectralTheorem, HankelProfile, PoissonRegularity, LaplaceInterior and LocalEmbedding. The H^(5/2) and C¹,¹ assumptions and nontrapping on the limiting family are explicit in the quantified statements. No family-dependent operator or stability estimate is supplied by the caller.

## Optional frame and realization invariance

BasisChoice21 uses distinct-degree orthogonality and the classical existence of 2j+1 orthonormal spherical harmonics on the surface at degree j. The input formulas only involve integrals restricted to the unit sphere. No assumption sets the ambient measure outside the sphere to zero. Extending the columns by zero gives an orthonormal family in the ambient space. Every column is orthogonal to all other degrees of any admitted Hilbert basis. The sum of degree projections puts it in the degree-j subspace. The two finite ranks are equal, so its span exhausts that subspace. The resolution and the reflection formula then identify the complete sphere chart.

InvariantChart21 applies the compact Weyl pairing theorem separately to both components of each complex symbol. Their compact support is obtained from the common carrier. Equality of chart reads and lifts proves equality of the packed operators for any two valid measurable inverses. The resulting representation relation, symbol germs and concrete operator class agree, including under a change of harmonic basis. This is a supplementary uniqueness result. The main joint proof fixes one admissible basis, transfer and quantization throughout.

## Remaining distinction

The operator statements depend on the displayed classical analytical inputs. The complementary basis comparison introduces two classical spectral facts only for that comparison. Neither logical axiom inspection nor syntactic reachability tests establish validity of the named classical theorems. The release evidence must identify its selected entry and the exact version of each module.
