import ScHalfEquation

/-!
Lemma 4.3, lines 913–914 and 944. The off-window inverse
of P-E is constructed only where the gap is nonzero, on the
actual spectral coordinates. Its norm includes the decay in E.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {p : Ω → ℝ} {Λ E κ δ : ℝ}

def gapFactor (δ Λ : ℝ) := δ/(δ+1+Λ)

theorem gap_factor_positive (hd : 0 < δ) (hl : 0 ≤ Λ) : 0 < gapFactor δ Λ :=
  div_pos hd (by positivity)

theorem relative_gap (hd : 0 < δ) (hl : 0 ≤ Λ)
    {«λ₀» : ℝ} (hs : |«λ₀»| ≤ Λ) (hg : δ ≤ |«λ₀»-E|) :
    gapFactor δ Λ * (1+|E|) ≤ |«λ₀»-E| := by
  have ht : |E| ≤ |«λ₀»-E| + Λ := by
    have h := abs_sub_le E «λ₀» 0
    rw [sub_zero,sub_zero,abs_sub_comm E «λ₀»] at h
    linarith
  rw [gapFactor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ht hd.le,mul_le_mul_of_nonneg_left hg hl]

def Away (Φ : Coordinates μ) (p : Ω → ℝ) (Λ E κ : ℝ) (f : Signal) : Prop :=
  InBand Φ p Λ f ∧
    ∀ᵐ ξ ∂μ, |p ξ-E| < κ*(1+|E|) → Φ f ξ = 0

def gapInverse (p : Ω → ℝ) (E κ : ℝ) (ξ : Ω) : ℂ :=
  if |p ξ-E| < κ*(1+|E|) then 0 else ((p ξ-E:ℝ):ℂ)⁻¹

theorem gap_multiplier (onto : Function.Surjective Φ) (hp : Measurable p)
    (hk : 0 < κ) (E : ℝ) :
    ∃ R : Op, ‖R‖ ≤ (κ*(1+|E|))⁻¹ ∧ Mult Φ (gapInverse p E κ) R := by
  have hm : Measurable (gapInverse p E κ) := by
    unfold gapInverse
    exact Measurable.ite (measurableSet_lt (hp.sub measurable_const).abs measurable_const)
      measurable_const (Complex.continuous_ofReal.measurable.comp
        (hp.sub measurable_const)).inv
  refine spectral_multiplier Φ onto hm (by positivity) ?_
  intro ξ
  unfold gapInverse
  split_ifs with h
  · rw [norm_zero]
    positivity
  · rw [norm_inv,Complex.norm_real,Real.norm_eq_abs]
    simpa only [one_div] using
      one_div_le_one_div_of_le (by positivity : 0 < κ*(1+|E|)) (le_of_not_gt h)

theorem away_input {χ : ℝ → ℝ} {H : Op}
    (hn : Mult Φ (fun ξ ↦ (χ (p ξ):ℂ)) H)
    (hs : ∀ r, Λ < |r| → χ r = 0) (hd : 0 < δ) (hl : 0 ≤ Λ)
    (hg : ∀ r, χ r ≠ 0 → δ ≤ |r-E|) (f : Signal) :
    Away Φ p Λ E (gapFactor δ Λ) (H f) := by
  have hzero (ξ : Ω) (ha : Λ < |p ξ|) : (χ (p ξ):ℂ) = 0 := by
    rw [hs _ ha,Complex.ofReal_zero]
  refine ⟨window_band hn hzero f,?_⟩
  filter_upwards [hn f] with ξ hξ
  intro hu
  have hz : χ (p ξ) = 0 := by
    by_contra h
    have hp : |p ξ| ≤ Λ := le_of_not_gt (fun ho ↦ h (hs _ ho))
    exact (not_lt_of_ge (relative_gap hd hl hp (hg _ h))) hu
  rw [hξ,hz,Complex.ofReal_zero,zero_mul]

variable {R Q : Op} {f : Signal}

theorem away_preserved (hr : Mult Φ (gapInverse p E κ) R)
    (hf : Away Φ p Λ E κ f) : Away Φ p Λ E κ (R f) := by
  refine ⟨band_map hr hf.1,?_⟩
  filter_upwards [hr f,hf.2] with ξ he hz
  intro h
  rw [he,hz h,mul_zero]

theorem gap_equation (hQ : Mult Φ (clipped p Λ) Q)
    (hr : Mult Φ (gapInverse p E κ) R) (hk : 0 < κ)
    (hf : Away Φ p Λ E κ f) :
    shifted Q E (R f) = f := by
  apply Φ.injective
  rw [shifted_at,map_sub,map_smul]
  apply Lp.ext
  filter_upwards [hQ (R f),hr f,hf.1,hf.2,
    Lp.coeFn_sub (Φ (Q (R f))) ((E:ℂ) • Φ (R f)),
    Lp.coeFn_smul (E:ℂ) (Φ (R f))] with ξ hq he hu hv hs ht
  rw [hs,Pi.sub_apply,ht,Pi.smul_apply,smul_eq_mul,hq,he]
  by_cases h₁ : |p ξ| ≤ Λ
  · by_cases h₂ : |p ξ-E| < κ*(1+|E|)
    · simp [hv h₂]
    · have hp : 0 < |p ξ-E| :=
        lt_of_lt_of_le (by positivity : 0 < κ*(1+|E|)) (le_of_not_gt h₂)
      have hn : ((p ξ-E:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp hp)
      simp only [clipped,if_pos h₁,gapInverse,if_neg h₂]
      rw [← sub_mul,← Complex.ofReal_sub,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  · simp [hu (lt_of_not_ge h₁)]

#print axioms gap_factor_positive
#print axioms relative_gap
#print axioms gap_multiplier
#print axioms away_input
#print axioms away_preserved
#print axioms gap_equation

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
