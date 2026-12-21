import Helmholtz.P1S6EmissionOperator

/-! Lemma 6.3, lines 2513–2555. Class C. The composition of a continuous kernel and an integrable kernel. The estimate only requires a pointwise bound after integration in the middle variable. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A F : Waves μ →L[ℂ] Waves μ} {T : Kernel Ω} {B : Ω → Ω → ℂ}

theorem composition_row (hB : Integrable (Function.uncurry B) (μ.prod μ))
    (hf : Represents μ F B) (T : Kernel Ω) (x : Ω) (g : C(Ω,ℂ)) :
    response μ T (F (embed μ g)) x =
      ∫ z, (∫ y, T x y * B y z ∂μ) * g z ∂μ := by
  have hi : Integrable (Function.uncurry (fun y z => T x y * (B y z * g z))) (μ.prod μ) := by
    simpa only [ContinuousMap.star_apply,starRingEnd_apply,star_star]
      using bounded_tests hB (star (T x)) g
  rw [response_eq]
  calc
    _ = ∫ y, ∫ z, T x y * (B y z * g z) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf g] with y hy
      rw [hy,integral_const_mul]
    _ = _ := by
      rw [integral_integral_swap hi]
      simp_rw [← mul_assoc,integral_mul_const]

def normCost (μ : Measure Ω) [IsFiniteMeasure μ] := ‖embed μ‖ * ‖embed μ 1‖

theorem composition_bound (hd : DenseRange (embed μ))
    (ha : Represents μ A (fun x y => T x y))
    (hB : Integrable (Function.uncurry B) (μ.prod μ)) (hf : Represents μ F B)
    {C : ℝ} (hc : 0 ≤ C) (he : ∀ x z, ‖∫ y, T x y * B y z ∂μ‖ ≤ C) :
    ‖A ∘L F‖ ≤ normCost μ * C := by
  refine dense_bound hd (by unfold normCost;positivity) (fun g => ?_)
  rw [comp_apply,kernel_complete hd ha]
  have h : ‖response μ T (F (embed μ g))‖ ≤ C * (‖embed μ 1‖ * ‖embed μ g‖) := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    rw [composition_row hB hf]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (test_L1 μ g) hc)
    rw [← integral_const_mul]
    have hg : Integrable (fun z => ‖g z‖) μ :=
      g.continuous.norm.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    refine norm_integral_le_of_norm_le (hg.const_mul C) (ae_of_all _ (fun z => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (he x z) (norm_nonneg _)
  refine ((embed μ).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_)
  unfold normCost
  ring

#print axioms composition_row
#print axioms composition_bound
end Helmholtz.Instability.P1HS

