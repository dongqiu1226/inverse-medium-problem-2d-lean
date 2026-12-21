import AngularJets
import InverseRegularity

/- Lemma B.1, original contribution, manuscript snapshot cfca6635.
The auxiliary construction q uses the imaginary part of the same G as
the cone estimate. No Fourier integrability, moment, smoothness, support,
or nonvanishing conditions are left as theorem parameters. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines

/-- Appendix B.1, inverse function for lines 2928–2942. -/
theorem candidate_hq {c : ℝ} (hc : 0 < c) {r D : ℕ} (hD : r+8 ≤ D) :
    ContDiff ℝ r (reconstructed (imagPart (Poles.candidate c (2*D)))) := by
  obtain ⟨hs,hb⟩ := candidate_hat_bounds hc hD
  exact inverse_regular (F := imagPart (Poles.candidate c (2*D)))
    (r := r) (D := D) hD hs hb

/-- Lemma B.1, the explicit pair satisfies all parts of the witness
predicate simultaneously. The bound c < 1/32 is retained at the paper
entry point. This construction only uses positivity of c. -/
theorem constructed_area {c : ℝ} {r D : ℕ}
    (hc : 0 < c) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D) :
    AreaWitness c r D (reconstructed (imagPart (Poles.candidate c (2*D))))
      (Poles.candidate c (2*D)) := by
  exact candidate_via_moments hc hr hD (candidate_hg hc D)
    (candidate_hh hc (by omega : 4 ≤ D))
    (candidate_hq hc (by omega : r+8 ≤ D))

/-- Paper Lemma B.1, lines 2844–2857. Class C. -/
theorem finite_area_goal : FiniteAreaGoal := by
  intro c hc _ r D hr hD
  exact ⟨reconstructed (imagPart (Poles.candidate c (2*D))),
    Poles.candidate c (2*D), constructed_area hc hr hD⟩

/-- Nonempty parameter range at both lower regularity endpoints. -/
theorem finite_area_endpoint :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ), AreaWitness (1/64) 6 20 q G :=
  finite_area_goal (1/64) (by norm_num) (by norm_num) 6 20 le_rfl (by decide)

#print axioms candidate_hq
#print axioms constructed_area
#print axioms finite_area_goal
#print axioms finite_area_endpoint
end Helmholtz.Concentration.Lines
end
