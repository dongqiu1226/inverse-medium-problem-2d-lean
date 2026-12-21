import Helmholtz.P1S6EmissionIBP

/-! Lemma 6.3, lines 2513–2555. Class C. Repeated nonstationary phase with moving directions and amplitudes. The derivative bound is exact in the semiclassical power, uniformly over a sequence of parameters. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Emission
open MeasureTheory Filter
open scoped Topology

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [Measure.IsAddHaarMeasure μ] {t : ℕ → ℝ} {v : ℕ → E} {D : ℝ}
  {φ b : ℕ → E → ℝ} {a : ℕ → E → ℂ} {s : Set E}

theorem gains_closed (ht : ∀ i, 0 < t i) (hv : ∀ i, ‖v i‖ ≤ D)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hb : Uniform b)
    (hs : IsCompact s) (ha : Uniform a)
    (hc : ∀ i, tsupport (a i) ⊆ s)
    (he : ∀ i y, y ∈ tsupport (a i) → b i y * fderiv ℝ (φ i) y (v i) = 1) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      ‖∫ y, a i y * osc (t i) (φ i) y ∂μ‖ ≤ C * t i^r := by
  induction r generalizing a with
  | zero =>
    obtain ⟨C,hC,h⟩ := sup_bound ha
    refine ⟨C * μ.real s,by positivity,fun i => ?_⟩
    rw [pow_zero,mul_one,← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=s)
      (fun y hy => mul_eq_zero_of_left
        (show a i y = 0 from Classical.byContradiction (fun hy' => hy (hc i (subset_tsupport _ hy')))) _)]
    exact norm_setIntegral_le_of_norm_le_const hs.measure_lt_top
      (fun y _ => by rw [norm_mul,osc_norm,mul_one];exact h i y)
  | succ r ih =>
    let g := fun i => step (v i) (b i) (a i)
    have hh : Uniform g := directional (product hb ha) hv
    have hk (i) := step_support (v i) (b i) (a i)
    obtain ⟨C,hC,h⟩ := ih hh (fun i => (hk i).trans (hc i))
      (fun i y hy => he i y (hk i hy))
    refine ⟨C,hC,fun i => ?_⟩
    have ht' : HasCompactSupport (a i) := hs.of_isClosed_subset (isClosed_tsupport _) (hc i)
    rw [integrate (ht i) (ha.1 i) ht' (hb.1 i) (hφ i) (v i)
      (fun y hy => he i y (subset_tsupport _ hy))]
    exact (mul_le_mul_of_nonneg_left (h i) (ht i).le).trans_eq (by ring)

theorem gains (ht : ∀ i, 0 < t i) (hv : ∀ i, ‖v i‖ ≤ D)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hb : Uniform b)
    (hs : IsCompact s) (ha : Uniform a)
    (hc : ∀ i y, a i y ≠ 0 → y ∈ s)
    (he : ∀ i y, a i y ≠ 0 → b i y * fderiv ℝ (φ i) y (v i) = 1) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      ‖∫ y, a i y * osc (t i) (φ i) y ∂μ‖ ≤ C * t i^r := by
  refine gains_closed ht hv hφ hb hs ha
    (fun i => closure_minimal (fun y hy => hc i y hy) hs.isClosed) ?_ r
  intro i y hy
  have hd : Continuous (fun z => fderiv ℝ (φ i) z (v i)) :=
    ((hφ i).fderiv_right (m:=∞) le_rfl).continuous.clm_apply continuous_const
  exact closure_minimal (s:=Function.support (a i)) (fun z hz => he i z hz)
    (isClosed_eq ((hb.1 i).continuous.mul hd) continuous_const) hy

#print axioms gains_closed
#print axioms gains
end Emission
end Helmholtz.Instability.P1Flow

