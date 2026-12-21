# Scope of the rate theorem

The direct Theorem 1.1 entry is Helmholtz.Main.theorem_1_1_direct in Standalone21. The combined entry Helmholtz.Instability.P1HS.Cone.full_rates_21 in FullRates21 selects F, K and Q once. Its parameter table gives the inputs for that declaration. Earlier joint statements have different parameter lists.

## Changes since the original chart checklist

The seven StandardChart obligations are all constructed in the combined rate proof. The older statement taking StandardChart as a parameter and its checklist describe an earlier route. The current combined proof still uses classical analysis on the indicated concrete operators.

| Constructed condition | Evidence in the later proof |
|---|---|
| ChartSymbols | The disk class uses the same Weyl action on two real components and the same chart transfer. Coherent21 constructs the normalized disk test for both symbols. |
| FunctionalSymbol | A compact positive energy window and uniform derivative estimates support the parameter-dependent multiplier calculation. |
| EllipticInverse | A shifted inverse is constructed on the actual harmonic degrees. The order of differentiation and the degree multiplicities enter the residual bound. |
| RightCut | The spatial mask is chosen inside the prescribed thickening. The identity region and the almost-everywhere inverse formulas give the tail estimate. |
| OutputCut | Local Fourier tests and exterior decay imply the disk wavefront properties, which are transported to the actual chart. |
| SupportProducts | The same class is used for contraction and for disjoint composition. A finite identity cover and the weighted residual estimate control the separated product. |
| Conjugation | The clock change, chart energy, Hamiltonian signs, smooth dependence and compact tube are established before applying compact Egorov transport. |

The compact profile rule, finite-cover composition estimate and compact Egorov theorem are explicit inputs to full_rates_21. Its whole-plane ellipticity and propagation input is specialized to the disk. This proof constructs the unit cutoff and the spectral cutoff error internally. The direct theorem does not take the Section 6 operator arguments. The list of logical axioms and the list of mathematical arguments answer different questions.

## Verification

An index name occurring in the proof graph need not be the only route to its mathematical statement. The historical index, alternate proof paths and input table should be read alongside the actual declaration. The independent clean build uses a separate directory. Its progress is recorded apart from the incremental replay.
