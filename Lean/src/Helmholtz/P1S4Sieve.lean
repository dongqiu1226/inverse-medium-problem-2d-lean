import Helmholtz.P1S4Selected

/-! Lemma 4.7, C. Large values after one or two compactly
supported integrations. These elementary estimates are used to
keep track of losses from the momentum cutoffs. -/
noncomputable section
open Set MeasureTheory
namespace Helmholtz.P1S4Sieve

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {S : Set X} {B : Set Y}
    {A C D : ℝ}

theorem bound (hs : MeasurableSet S) (hμ : μ S ≠ ⊤)
    {f : X → ℂ} (hz : ∀ x, x ∉ S → f x = 0) (hb : ∀ x ∈ S, ‖f x‖ ≤ A) :
    ‖∫ x, f x ∂μ‖ ≤ μ.real S * A := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator hs]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable_indicator_iff hs).mpr (integrableOn_const hμ)) ?_
  filter_upwards with x
  by_cases h : x ∈ S
  · rw [indicator_of_mem h]
    exact hb x h
  · simp [h,hz x h]

theorem witness (hs : MeasurableSet S) (hμ : μ S ≠ ⊤)
    {f : X → ℂ} (hz : ∀ x, x ∉ S → f x = 0)
    (h : μ.real S * A < ‖∫ x, f x ∂μ‖) :
    ∃ x ∈ S, A < ‖f x‖ := by
  by_contra! hm
  exact h.not_ge (bound hs hμ hz hm)

theorem witness_pair (hs : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hb : MeasurableSet B) (hν : ν B ≠ ⊤)
    {f : X → Y → ℂ} (hz : ∀ x y, (x,y) ∉ S ×ˢ B → f x y = 0)
    (h : μ.real S * (ν.real B * A) < ‖∫ x, ∫ y, f x y ∂ν ∂μ‖) :
    ∃ x ∈ S, ∃ y ∈ B, A < ‖f x y‖ := by
  have he (x) (hx : x ∉ S) : (∫ y, f x y ∂ν) = 0 := by
    simp only [fun y => hz x y (fun h => hx h.1),integral_zero]
  obtain ⟨x,hx,h₁⟩ := witness hs hμ he h
  exact ⟨x,hx,witness hb hν (fun y hy => hz x y (fun h => hy h.2)) h₁⟩

theorem product {a b : ℂ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A)
    (h : A * D < ‖a*b‖) : D < ‖a‖ ∧ D < ‖b‖ := by
  rw [norm_mul] at h
  have hp := (norm_nonneg _).trans ha
  constructor
  · by_contra! hl
    rw [mul_comm ‖a‖] at h
    exact h.not_ge (mul_le_mul hb hl (norm_nonneg _) hp)
  · by_contra! hl
    exact h.not_ge (mul_le_mul ha hl (norm_nonneg _) hp)

theorem triple {a b c : ℂ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) (hc : ‖c‖ ≤ A)
    (h : A^2 * D < ‖a*b*c‖) : D < ‖a‖ ∧ D < ‖b‖ ∧ D < ‖c‖ := by
  have hp := (norm_nonneg _).trans ha
  have hab : ‖a*b‖ ≤ A^2 := by rw [norm_mul,sq]; exact mul_le_mul ha hb (norm_nonneg _) hp
  rw [norm_mul] at h
  have h₁ : A * D < ‖a*b‖ := by
    by_contra! h'
    rw [mul_comm ‖a*b‖] at h
    exact h.not_ge ((mul_le_mul hc h' (norm_nonneg _) hp).trans_eq (by ring))
  have h₂ : D < ‖c‖ := by
    by_contra! h'
    exact h.not_ge (mul_le_mul hab h' (norm_nonneg _) (sq_nonneg _))
  exact ⟨(product ha hb h₁).1,(product ha hb h₁).2,h₂⟩

#print axioms bound
#print axioms witness
#print axioms witness_pair
#print axioms product
#print axioms triple
end Helmholtz.P1S4Sieve
end
