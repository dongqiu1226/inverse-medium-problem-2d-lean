import GeUniformRemainder

/-!
Paper: Appendix B.2, Lemma realtravel, lines 2951–3002.
Classification C. Both original clauses for the same μ and Φ.
The explicit pending classical input is independent of all metric
jets, phase jets and recovery estimates. It carries neither a Taylor
remainder nor any parameter-uniform derivative estimate.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

theorem travel_all (bSimple : SimpleEndpoint) {J : ℕ} {m : ℝ}
    {μ : ℝ → MetricJet} {Φ : ℝ → PhaseJet}
    (hi : TravelInput J m μ Φ) : TravelConclusion J μ Φ := by
  refine ⟨stationary_all bSimple hi,?_⟩
  intro c hc
  obtain ⟨_,hm,C,h₀,hC,hh₀,H⟩ := input_data hi
  obtain ⟨η,hη,G⟩ := uniform_remainder bSimple J hm hC hc
  refine ⟨travelCost J C c,min h₀ η,travelCost_pos J hC.le hc,lt_min hh₀ hη,?_⟩
  intro h hh
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh.2
  obtain ⟨hμ,_,_,_,hb⟩ := H h ⟨hh.1,h₁⟩
  exact G h ⟨hh.1,h₂⟩ (μ h) hμ hb

#print axioms travel_all
end Helmholtz.Concentration.BTwo.Ge
end
