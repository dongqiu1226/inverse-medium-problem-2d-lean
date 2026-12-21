import ScTubeClock

/-!
Lemma 4.2, lines 855–872. Uniform compact supports
and genuine moment bounds for the actual moving family
in the original phase variables.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Metric


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {θ d r ε : ℝ} {a b : ℝ → ℝ}

theorem clock_compact (L : Phase ≃L[ℝ] H) (z v : H)
    (hd : 0 < d) (hr : 0 < r) (he : ε ∈ Icc (0:ℝ) 1)
    (ha : TubeCutoff θ a) (hb : ClockPlateau d r b) :
    HasCompactSupport (Function.uncurry (rotatingClock L b a r ε z v)) := by
  let P := d+r/12
  let M := P + r+3*P + ‖z‖ + P*‖v‖
  have hp : 0 < P := by unfold P; positivity
  refine (isCompact_closedBall (0:ℝ × Phase) M).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ isClosed_closedBall)
  rintro ⟨t,p⟩ hn
  let X := embedPhase L p - z + t • v
  let R := r+3*ε*t
  change b t * a (‖X‖^2/R^2) ≠ 0 at hn
  have ht : t ∈ tsupport b := subset_closure (left_ne_zero_of_mul hn)
  have hR : 0 < R := clock_ratio_positive hr he hb ht
  have hu : |t| ≤ P := by
    obtain ⟨h₁,h₂⟩ := hb.support ht
    exact abs_le.mpr ⟨by unfold P; linarith,h₂⟩
  have hs : ‖X‖^2/R^2 < 1 := lt_of_not_ge fun h ↦
    right_ne_zero_of_mul hn (ha.outside _ h)
  have hs' : ‖X‖ < R := by
    rw [div_lt_iff₀ (by positivity : 0 < R^2),one_mul] at hs
    nlinarith [norm_nonneg X]
  have h₁ : R ≤ r+3*P := by
    unfold R
    have ht' := (le_abs_self t).trans hu
    nlinarith [mul_le_mul_of_nonneg_left ht' he.1,mul_le_mul_of_nonneg_right he.2 hp.le]
  have h₂ : ‖t • v‖ ≤ P*‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have h₃ := norm_add_le (X-t • v) z
  have h₄ := norm_sub_le X (t • v)
  rw [show X - t • v + z = embedPhase L p by unfold X; abel] at h₃
  have h₅ : ‖p‖ ≤ M := by
    unfold M
    linarith [expand_phase L p]
  rw [mem_closedBall,Prod.dist_eq,max_le_iff]
  change dist t (0:ℝ) ≤ M ∧ dist p (0:Phase) ≤ M
  rw [dist_zero_right,dist_zero_right,Real.norm_eq_abs]
  exact ⟨hu.trans (by unfold M; linarith [norm_nonneg z,mul_nonneg hp.le (norm_nonneg v)]),h₅⟩

theorem tube_clock (L : Phase ≃L[ℝ] H) (z v : H)
    (hd : 0 < d) (hr : 0 < r) (he : ε ∈ Icc (0:ℝ) 1)
    (ha : TubeCutoff θ a) :
    ∃ q : ClockSymbol, RegularClock q ∧ ∀ T s : ℝ, T ≤ d → s ∈ Icc 0 T →
      q (T-s) = fun p ↦ moving a r ε T z v s (embedPhase L p) := by
  obtain ⟨b,hb⟩ := clock_plateau hd hr
  exact ⟨rotatingClock L b a r ε z v,
    ⟨clock_smooth L z v hr he ha hb,clock_compact L z v hd hr he ha hb⟩,
    fun _ _ ht hs ↦ clock_matches L z v hb ht hs a ε⟩

theorem tube_moments (L : Phase ≃L[ℝ] H) (z v : H)
    (hd : 0 < d) (he : ε ∈ Icc (0:ℝ) 1) (N j : ℕ)
    (ha : TubeCutoff θ a) :
    ∃ D : ℝ, 0 < D ∧ ∀ T s : ℝ, T ≤ d → s ∈ Icc 0 T →
      let q := fun p ↦ tubeSymbol a N d ε T z v j s (embedPhase L p)
      Regular q ∧ KernelBudget q D := by
  obtain ⟨q,hq,h⟩ := tube_clock L z v hd (layer_positive hd N j) he ha
  obtain ⟨D,hD,hb⟩ := clock_budget hq
  refine ⟨D,hD,?_⟩
  intro T s ht hs
  have hc : Regular (q (T-s)) ∧ KernelBudget (q (T-s)) D :=
    ⟨clock_freeze hq _,hb _⟩
  rw [h T s ht hs] at hc
  exact hc

#print axioms clock_compact
#print axioms tube_clock
#print axioms tube_moments

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
