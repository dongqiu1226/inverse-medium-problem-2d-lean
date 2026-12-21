import Helmholtz.P1S4ZoomWindows

/-! Lemma 4.4, C. A positive spectral profile keeps the initial
momentum uniformly away from zero. The output symbol only
needs a fixed upper momentum bound. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile
namespace Helmholtz.P1S4Local

variable {χ : ℝ → ℝ} {a : Plane → ℝ} {c l κ : ℝ}

theorem gap_energy (H : Profile χ) :
    ∃ l : ℝ, 0 < l ∧ ∀ E ∈ tsupport χ, 2*l ≤ E := by
  by_cases hs : (tsupport χ).Nonempty
  · obtain ⟨u,hu,hm⟩ := H.compact.isCompact.exists_isMinOn hs continuous_id.continuousOn
    have hp : 0 < u := H.positive hu
    exact ⟨u/2,by positivity,fun E hE => by
      rw [show (2:ℝ)*(u/2) = u by ring]
      exact hm hE⟩
  exact ⟨1,zero_lt_one,fun E hE => (hs ⟨E,hE⟩).elim⟩

theorem lower_momentum (hc : 0 < c) (hl : 0 < l) (hχ : ∀ E ∈ tsupport χ, 2*l ≤ E)
    (ha : ∀ x, c ≤ a x) (hk : κ ≤ l) {z : Pair}
    (he : ∃ E ∈ tsupport χ, |‖z.2‖^2/a z.1 - E| < κ) :
    Real.sqrt (l*c) ≤ ‖z.2‖ := by
  obtain ⟨E,hE,h⟩ := he
  have hp := hc.trans_le (ha z.1)
  have ht : l ≤ ‖z.2‖^2/a z.1 := by linarith [(abs_lt.mp h).1,hχ E hE]
  exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,(mul_le_mul_of_nonneg_left (ha z.1)
    hl.le).trans ((le_div_iff₀ hp).mp ht)⟩)

#print axioms gap_energy
#print axioms lower_momentum
end Helmholtz.P1S4Local
end
