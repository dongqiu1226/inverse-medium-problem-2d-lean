import Helmholtz.P1S4RayCost
import Helmholtz.P1S4RowLocal

/-! Lemma 4.2, lines 895–898, C. Construct smooth L² rows
from the original cutoff definition, with constants uniform in
small h and with the order chosen before the small-h threshold. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mean Helmholtz.P1S4Rows
open Helmholtz.P1S4Reference
open scoped ContDiff
namespace Helmholtz.P1S4Embed

structure Realization (B : Op) (u : Plane → State) : Prop where
  smooth : ContDiff ℝ ∞ u
  acts : ∀ f : State, ⇑(B f) =ᵐ[volume] fun x => inner ℂ (u x) f

variable {b : Kernel} {B : ℝ → Op} {p : Pair} {d : ℝ}

theorem finite_budget (hb : Cutoff b B) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ j ≤ N, ∀ z, ‖iteratedFDeriv ℝ j (b h) z‖ ≤ C := by
  induction N with
  | zero =>
    obtain ⟨C,hC,h₁⟩ := hb.2.1 0
    refine ⟨C,hC,?_⟩
    filter_upwards [h₁] with h hh i hi
    have hi' : i = 0 := by omega
    subst i
    exact hh
  | succ N ih =>
    obtain ⟨C,hC,h₁⟩ := ih
    obtain ⟨D,_,h₂⟩ := hb.2.1 (N+1)
    refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
    filter_upwards [h₁,h₂] with h h₃ h₄ i hi x
    rcases hi.eq_or_lt with rfl|hi
    · exact (h₄ x).trans (le_max_right _ _)
    · exact (h₃ i (Nat.le_of_lt_succ hi) x).trans (le_max_left _ _)

theorem realizations (hb : Cutoff b B) (hl : ∀ᶠ h in 𝓝[>] (0:ℝ), Local b p d h) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ u : Plane → State,
      Realization (B h) u ∧ ∀ j ≤ N, ∀ z, ‖iteratedFDeriv ℝ j u z‖ ≤ C*(h^(j+1))⁻¹ := by
  obtain ⟨R,hR,h₁⟩ := compact_support hl
  obtain ⟨D,hD,h₂⟩ := finite_budget hb (N+1)
  obtain ⟨_,_,h₃⟩ := hb.1
  refine ⟨price N D R,price_pos hD hR N,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),h₁,h₂,h₃,physical hb hl]
    with h hh h₀ h₄ h₅ h₆ h₇
  have hr : 0 < h := hh
  have hbudget : Budget (b h) D R := by
    refine ⟨h₆.1,hR,hD,?_,?_,h₄⟩
    · intro z
      simpa only [norm_iteratedFDeriv_zero] using h₅ 0 (Nat.zero_le _) z
    · intro z
      simpa only [norm_iteratedFDeriv_one] using h₅ 1 (by omega) z
  refine ⟨row h₆.1 h (div_pos hR hr),⟨smooth_row _ _ _,?_⟩,
    ray_cost_bound h₆.1 hD hR hr (show h < 1 from h₀).le N (fun i hi => h₅ i (by omega))⟩
  intro f
  filter_upwards [h₇ f] with x hx
  exact hx.trans (represent hbudget hr x f).symm

#print axioms finite_budget
#print axioms realizations
end Helmholtz.P1S4Embed
end
