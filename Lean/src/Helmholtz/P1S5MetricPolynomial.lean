import Helmholtz.P1S5ParameterRate

/-!
Class C. Lemma 5.9, source/main.tex 3112–3118.
The mixed estimates for the entire metric polynomial follow from
the finite list of nonconstant coefficients.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000


variable {N : ℕ} {p : ℝ} {μ : ℝ → MetricJet}

theorem ParamRate.zero (N : ℕ) (p : ℝ) :
    ParamRate N p (fun _ _ _ => 0) := by
  have hf : Rate N p (fun _ _ => 0) := by
    refine ⟨fun _ _ _ _ => contDiffAt_const,?_⟩
    intro j _
    refine ⟨0,le_rfl,?_⟩
    intro h _ z _
    simp
  simpa only [mul_zero] using hf.monomial 0

theorem metric_polynomial (J : ℕ) (h₀ : ∀ h z, μ h 0 z = 1)
    (hr : ∀ j ≤ J, 0 < j → Rate N p (fun h z => (h^j)⁻¹*μ h j z)) :
    ParamRate N p (fun h z t => metricValue (μ h) J z (t/h) - 1) := by
  induction J with
  | zero =>
    simpa [metricValue,h₀] using (ParamRate.zero N p)
  | succ J ih =>
    have hu := ih (fun j hj => hr j (by omega))
    have hv := (hr (J+1) le_rfl (by omega)).monomial (J+1)
    have he : (fun h z t => metricValue (μ h) (J+1) z (t/h) - 1) =
        fun h z t => (metricValue (μ h) J z (t/h) - 1) +
          t^(J+1) * ((h^(J+1))⁻¹ * μ h (J+1) z) := by
      funext h z t
      unfold metricValue
      rw [Finset.sum_range_succ,div_pow]
      ring
    rw [he]
    exact hu.add hv

#print axioms ParamRate.zero
#print axioms metric_polynomial
end Helmholtz.P1S5Flow
end
