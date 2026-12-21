# Historical input checklist

This page records earlier statements. For full_rates_21 see the [current chart checklist](CurrentScope.md) and [exact parameters](Parameters21.md). The seven chart conditions below are derived for the newer combined entry under the stated analytic hypotheses.

# Which results use the seven spherical chart conditions?

The seven conditions enter the spherical half-period argument for Lemma 6.2, in the proof of Theorem 1.3. See the manuscript at lines 2393–2423. They occur in the combined statements because those statements include the instability conclusions. There is an independent proof of the Theorem 1.1 stability bounds and Proposition 4.1 in [PhysicalQuantizer.lean](src/PhysicalQuantizer.lean#L300). Its inputs include a weak Fourier action, a Taylor bound, a tested Gårding inequality and the forward and propagation inputs. Its signature has no spherical chart condition.

## Quantifier order

[StandardChart](src/WFC1FinishAtlas.lean#L18) fixes the spherical chart first. For each transfer and each sequence of frequencies at least one, with strictly decreasing scales tending to zero, it asks for a single operator class on the spherical wave space. All seven conditions must hold for that class. The class can depend on the transfer and the sequence. Seven independent choices would not suffice.

| Condition | What must agree |
|---|---|
| [ChartSymbols](src/WFC1NextParametrix.lean#L17) | Compact support, open core, moderate bounds and quantization on this chart |
| [FunctionalSymbol](src/WFC1NextParametrix.lean#L57) | Spectral multiplier composition and the core where the multiplier equals one |
| [EllipticInverse](src/WFC1NextParametrix.lean#L35) | A moderate inverse modulo a negligible error for the shifted generator on its graph |
| [RightCut](src/WFC1FinishLocality.lean#L41) | Spatial cutoff using the specified transfer on the support of the input |
| [OutputCut](src/WFC1FinishCapture.lean#L36) | High momentum tightness and finite momentum control of the complement |
| [SupportProducts](src/WFC1FinishConjugation.lean#L49) | Microsupport contraction and negligible products under the core inclusion |
| [Conjugation](src/WFC1FinishConjugation.lean#L40) | Admissibility and support control along the specified trace for every allowed time sequence |

[chart_rules](src/WFC1FinishAtlas.lean#L27) extracts that class once. It derives locality, capture and the estimate off the flow relation before invoking round calculus. [lens_windows_b8](src/CriticalB8.lean#L295) calls the round calculus through `Surface.complete_round`. The high-frequency conclusion also depends on the disk estimates, the spectral data and the interface to the same physical forward operator.

## Effect of the two combined statements

[JointPhysical](src/JointPhysical.lean) uses [standard_from_area](src/ChartTransfer.lean#L76). The proof chooses the transfer supplied by the area formula and moves the two transfer-dependent cuts to any other admissible inverse. Equality of the induced read and lift operations permits this step. This reduces the inverse-choice obligation. The hypothesis still supplies the common class and its seven properties.

[JointB9](src/JointB9.lean) receives `Surface.StandardChart basis.chart` directly. It forwards that argument to [complete_readings_b8](src/ReleaseB8.lean). It connects the upper and lower estimates to a common approximation, the high-frequency and low-frequency windows to a common diagonal, and the fixed-background readings to the same forward operator. It does not construct the spherical calculus. The two combined statements quantify their own forward operators. Independent existential witnesses cannot be identified without a separate compatibility argument.

A classical calculus theorem can supply the seven conclusions only after matching the chart, measure, transfer, symbol domain, support convention, generator, time interval and scale hypotheses. The current statements leave this application open. Section 4 uses a separate physical operator system. Its remaining applicability checks are listed in [the mathematical review](MathematicalReview.md).

The [B10 combined statement](src/JointB10.lean) also exposes the chart requirement through [section_six_b10](src/CriticalPublic.lean). The [independent Section 5 statement](src/FiveB10.lean) has no spherical input. The proof traces distinguish these dependencies.

## Chart reductions in Integrated21

The [combined proof](src/Integrated21.lean) obtains one admissible class from the chart hypothesis before using any of its properties. The [shifted inverse](src/SphereInverse.lean) uses the harmonic resolution, the spectral shift and the product estimates. Its graph estimate requires both resolvent composition and a negligible differentiated product on separated supports. The [right cutoff proof](src/ChartLocal21.lean) uses chart confinement, a positive spatial gap and decay for inputs vanishing almost everywhere on the thickened image.

These arguments replace the direct inverse and right cutoff assumptions in this entry. Their new hypotheses still have to hold for the chosen class. In particular, boundedness of a spectral action alone does not imply all-order spectral separation. The transfer supplied by the area formula is used throughout the chart construction. The identification of the physical disk action uses equality on the common testing class, independently of the spherical inverse choice.
## A concrete class for the next chart argument

[ChartModel21](src/ChartModel21.lean) specifies a class using one disk action, transfer, spherical degree decomposition and scale sequence. A representative consists of a compactly supported pair of real symbols and a spatial cutoff. Its difference from the given operator must be negligible in norm and have uniformly decaying matrix elements in both harmonic degrees. Admissibility includes a separate moderate growth requirement.

The zero and unit germs describe the support complement and core, respectively. Disjointness uses a pointwise packet lower bound on differences of the packed operators. The existence of these definitions and the symbol comparison do not alone prove the propagation and multiplier estimates for this class. The integrated theorem above still takes a class as a hypothesis.
