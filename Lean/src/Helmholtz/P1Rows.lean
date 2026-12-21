import Helmholtz.P1Quarter
import Helmholtz.P1Even

/-! Lemma 4.7, lines 1122 and 1143–1149. C. Convert local row
bounds into a physical Hilbert–Schmidt estimate. A finite sum is
integrated first, so arbitrary angular Hilbert bases are allowed. -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.Scattering
open scoped FourierTransform SchwartzMap
namespace Helmholtz.P1Rows

variable {ι X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

/-- The row norm bound is required only on the region seen by f. -/
theorem weighted (b : HilbertBasis ι ℂ X) (V : Plane → X) (f : Signal)
    (U : X →L[ℂ] Signal) {R : ℝ}
    (hrow : ∀ᵐ x ∂volume, f x ≠ 0 → ‖V x‖ ≤ R)
    (hU : ∀ i, ∀ᵐ x ∂volume, U (b i) x = f x * inner ℂ (V x) (b i)) :
    ∃ E : ℝ, HasSum (fun i => ‖U (b i)‖^2) E ∧ E ≤ R^2 * ‖f‖^2 := by
  have hfin (s : Finset ι) : ∑ i ∈ s, ‖U (b i)‖^2 ≤ R^2 * ‖f‖^2 := by
    let G := fun i x => ‖U (b i) x‖^2
    have hi (i : ι) : Integrable (G i) := (Lp.memLp (U (b i))).norm.integrable_sq
    have he : ∑ i ∈ s, ‖U (b i)‖^2 = ∫ x, ∑ i ∈ s, G i x := by
      rw [integral_finsetSum s (fun i _ => hi i)]
      exact Finset.sum_congr rfl fun i _ => signal_energy _
    rw [he, signal_energy f, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum s (fun i _ => hi i))
      ((Lp.memLp f).norm.integrable_sq.const_mul _) ?_
    have hsim : ∀ᵐ x ∂volume, ∀ i ∈ s, U (b i) x = f x * inner ℂ (V x) (b i) :=
      (ae_ball_iff s.countable_toSet).mpr (fun i _ => hU i)
    filter_upwards [hrow,hsim] with x hx hxi
    change ∑ i ∈ s, G i x ≤ R^2 * ‖f x‖^2
    have hrew : ∑ i ∈ s, G i x =
        ‖f x‖^2 * ∑ i ∈ s, ‖inner ℂ (b i) (V x)‖^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i his => ?_
      unfold G
      rw [hxi i his,norm_mul,mul_pow,norm_inner_symm]
    rw [hrew,mul_comm (R^2)]
    by_cases hf : f x = 0
    · simp [hf]
    have hb := (hilbert_parseval b (V x)).summable.sum_le_tsum s
      (fun i _ => sq_nonneg _)
    rw [(hilbert_parseval b (V x)).tsum_eq] at hb
    exact mul_le_mul_of_nonneg_left (hb.trans (pow_le_pow_left₀
      (norm_nonneg _) (hx hf) 2)) (sq_nonneg _)
  have hp : 0 ≤ (fun i => ‖U (b i)‖^2) := fun i => sq_nonneg _
  exact ⟨_,(summable_of_sum_le hp hfin).hasSum,Real.tsum_le_of_sum_le hp hfin⟩

/-- The left factor is already the transpose required by the paper.
No identification of transpose with adjoint occurs here. -/
theorem column_bound (b : HilbertBasis ι ℂ X) (V : Plane → X) (f : Signal)
    (U : X →L[ℂ] Signal) (D : Signal →L[ℂ] Z) {R : ℝ} (hr : 0 ≤ R)
    (hrow : ∀ᵐ x ∂volume, f x ≠ 0 → ‖V x‖ ≤ R)
    (hU : ∀ i, ∀ᵐ x ∂volume, U (b i) x = f x * inner ℂ (V x) (b i)) :
    ∃ E : ℝ, HasSum (fun i => ‖D (U (b i))‖^2) E ∧
      Real.sqrt E ≤ ‖D‖ * R * ‖f‖ := by
  obtain ⟨A,hA,ha⟩ := weighted b V f U hrow hU
  obtain ⟨E,hE,he⟩ := hs_left b U D hA
  refine ⟨E,hE,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  rw [mul_pow,mul_pow,mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))

theorem high_v (β : 𝓢(Plane,ℂ)) (hb : ∀ ξ, ‖β ξ‖ ≤ 1)
    (hs : ∀ ξ, ‖ξ‖ ≤ 1 → β ξ = 1)
    {h ε R A : ℝ} (hh : 0 < h) (he : 0 < ε) (hr : 0 ≤ R) (ha : 0 ≤ A)
    (v : Signal) (hq : Integrable (MeasuredFamily.quarterDensity v))
    (θ : Plane → ℂ) (hm : Measurable θ) (ht : ∀ x, ‖θ x‖ ≤ 1)
    (hθ : ∀ᵐ x ∂volume, v x ≠ 0 → θ x = 1)
    (b : HilbertBasis ι ℂ X) (V : Plane → X)
    (U : X →L[ℂ] Signal) (D : Signal →L[ℂ] Z)
    (hd : ‖D‖ ≤ A*h^(1+7/16:ℝ))
    (hrow : ∀ᵐ x ∂volume, v x ≠ 0 ∨ θ x ≠ 0 → ‖V x‖ ≤ R)
    (hU : ∀ i, ∀ᵐ x ∂volume, U (b i) x =
      (v x - θ x * 𝓕⁻ (P1Low.low β h ε v) x) * inner ℂ (V x) (b i)) :
    ∃ E : ℝ, HasSum (fun i => ‖D (U (b i))‖^2) E ∧
      Real.sqrt E ≤ h^(1+7/16:ℝ) * h^(1/4:ℝ) *
        ((2*A*R/ε^(1/4:ℝ)) * MeasuredFamily.quarter v) := by
  obtain ⟨w,hw,hb'⟩ := P1Quarter.physical_bound β hb hs hh he v hq θ hm ht hθ
  have hwr : ∀ᵐ x ∂volume, w x ≠ 0 → ‖V x‖ ≤ R := by
    filter_upwards [hrow,hw] with x hx hwe
    intro hn
    apply hx
    by_contra! hc
    simp [hwe,hc.1,hc.2] at hn
  have hu : ∀ i, ∀ᵐ x ∂volume, U (b i) x = w x * inner ℂ (V x) (b i) := by
    intro i
    filter_upwards [hU i,hw] with x hi hwe
    rw [hi,hwe]
  obtain ⟨E,hE,he'⟩ := column_bound b V w U D hr hwr hu
  refine ⟨E,hE,he'.trans ?_⟩
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hd hr) hb' (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [Real.div_rpow hh.le he.le]
  ring

#print axioms weighted
#print axioms column_bound
#print axioms high_v
end Helmholtz.P1Rows
end

