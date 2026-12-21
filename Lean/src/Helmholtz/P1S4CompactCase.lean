import Helmholtz.P1S4LowLow

/-! Lemma 4.7, C. Propagation estimates are needed only on the
compact support of the two physical factors. The other alternative
uses unchanged (frequency-localized) kernels on the entire plane. -/
noncomputable section
open Set MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Path
open Helmholtz.P1S4Frequency Helmholtz.P1S4Integral Helmholtz.P1S4Mass
open Helmholtz.P1S4Triple
namespace Helmholtz.P1S4Box

theorem small_product {a b c : ℂ} {U G : ℝ}
    (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) (hc : ‖c‖ ≤ U)
    (h : ‖a‖ ≤ G ∨ ‖b‖ ≤ G ∨ ‖c‖ ≤ G) :
    ‖a‖*‖b‖*‖c‖ ≤ U^2*G := by
  have hu := (norm_nonneg _).trans ha
  rcases h with h|h|h
  · exact (mul_le_mul (mul_le_mul h hb (norm_nonneg _) ((norm_nonneg _).trans h))
      hc (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans h) hu)).trans_eq (by ring)
  · exact (mul_le_mul (mul_le_mul ha h (norm_nonneg _) hu)
      hc (norm_nonneg _) (mul_nonneg hu ((norm_nonneg _).trans h))).trans_eq (by ring)
  · exact (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hu)
      h (norm_nonneg _) (mul_nonneg hu hu)).trans_eq (by ring)

theorem compact {L N q v : Field} {K : Kernel} {U G Q V S : ℝ}
    (hg : 0 ≤ G) (hq : Mass q S U G Q) (hv : Mass v S U G V)
    (hk : KernelBounds L N K U) {Ω : Set Plane}
    (h₁ : ∀ z, q z ≠ 0 → z ∈ Ω) (h₂ : ∀ y, v y ≠ 0 → y ∈ Ω)
    (hm : ∀ z ∈ Ω, ∀ y ∈ Ω, ‖L z‖ ≤ G ∨ ‖K z y‖ ≤ G ∨ ‖N y‖ ≤ G) :
    ‖term L N K q v‖ ≤ U^4 * G * Q * V := by
  let C := U^2*G
  have hc : 0 ≤ C := by unfold C; positivity
  have hqi : 0 ≤ ∫ z, ‖q z‖ := integral_nonneg fun _ => norm_nonneg _
  have hvi : 0 ≤ ∫ y, ‖v y‖ := integral_nonneg fun _ => norm_nonneg _
  unfold term
  refine (norm_integral_le_integral_norm _).trans ?_
  have he : (∫ y, ‖v y‖ * ((∫ z, ‖q z‖)*C)) ≤ U^4*G*Q*V := by
    rw [integral_mul_const]
    exact (mul_le_mul hv.physical (mul_le_mul_of_nonneg_right hq.physical hc)
      (mul_nonneg hqi hc) (hvi.trans hv.physical)).trans_eq (by unfold C; ring)
  refine le_trans ?_ he
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hv.space.norm.mul_const _) ?_
  filter_upwards with y
  by_cases hy : v y = 0
  · simp [hy]
  rw [← mul_assoc,← integral_const_mul,← integral_mul_const,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((hq.space.norm.mul_const _).const_mul _) ?_
  filter_upwards with z
  by_cases hz : q z = 0
  · simp [hz]
  have hb := small_product (hk.left z) (hk.middle z y) (hk.right y)
    (hm _ (h₁ z hz) _ (h₂ y hy))
  simp only [norm_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (norm_nonneg (q z))) (norm_nonneg (v y)))
  ring_nf
  exact le_rfl

#print axioms small_product
#print axioms compact
end Helmholtz.P1S4Box
end
