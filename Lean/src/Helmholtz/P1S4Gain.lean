import Helmholtz.P1S4Moving
import Helmholtz.P1S4ShortActual

/-! Lemma 4.4, C. The single-factor propagation estimate is
isolated from the two-factor angle argument. It is requested only
on bounded physical time and space scales. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1ShortJoin Helmholtz.P1S4Short
open scoped Real
namespace Helmholtz.P1S4Actual

def Gain (m : ℝ → Plane → ℝ) (b : Symbol) (K : Term) :=
  ∀ R > (0:ℝ), ∀ ε > (0:ℝ), ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y t, distance x y (h*tau t) ≤ R →
      Miss (m h) b ε x y (h*tau t) →
      weight h x y (h*tau t)^N * ‖K h x y t‖ ≤ C

variable {m : ℝ → Plane → ℝ} {b : Symbol} {K : Term} {L : Plane → ℂ}

theorem Gain.twist (hk : Gain m b K) (hl : Continuous L) (hlk : HasCompactSupport L) :
    Gain m b (P1S4Actual.twist id L K) := by
  intro R hR ε he N
  obtain ⟨C,hC,h₁⟩ := hk R hR ε he N
  obtain ⟨B,hB,h₂⟩ := bounded_cutoff hlk hl
  refine ⟨C*B,mul_pos hC hB,?_⟩
  filter_upwards [h₁] with h hh x y t hr hs
  rw [P1S4Actual.twist,id_eq,norm_mul,← mul_assoc]
  exact mul_le_mul (hh _ _ _ hr hs) (h₂ y) (norm_nonneg _) hC.le

#print axioms Gain.twist
end Helmholtz.P1S4Actual
end
