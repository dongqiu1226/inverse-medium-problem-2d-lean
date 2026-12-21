import HourFSpectral

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.P1S4Spectrum (Interval Symbol coordinate)

/-! Remove pointwise positivity of the chosen representative p. A
negative spectral set can be invisible to an L² realization. Test the
graph with the bounded multiplier 1_{p<0}/(1+|p|), retaining maximal
domain membership even for an unbounded spectral coordinate. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Φ : Coordinates μ}
    {p : Ω → ℝ} {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {h : ℝ} {Q : Op} {U : ℝ → Op}

def negativeTest (p : Ω → ℝ) (ξ : Ω) : ℂ :=
  if p ξ < 0 then (((1 + |p ξ|)⁻¹:ℝ):ℂ) else 0

theorem negative_bounds (p : Ω → ℝ) (ξ : Ω) :
    ‖negativeTest p ξ‖ ≤ 1 ∧ ‖(p ξ:ℂ) * negativeTest p ξ‖ ≤ 1 := by
  by_cases hh : p ξ < 0
  · rw [negativeTest,if_pos hh,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ (1 + |p ξ|)⁻¹ by positivity),Real.norm_eq_abs]
    constructor
    · exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    linarith
  simp [negativeTest,hh]

theorem spectral_nonnegative_support (onto : Function.Surjective Φ) (hp : Measurable p)
    (hpos : ∀ x y, spectralGraph Φ p x y → 0 ≤ (inner ℂ x y).re)
    (f : Signal) : ∀ᵐ ξ ∂μ, p ξ < 0 → Φ f ξ = 0 := by
  have hm : Measurable (negativeTest p) :=
    Measurable.ite (measurableSet_lt hp measurable_const)
      (Complex.continuous_ofReal.measurable.comp (measurable_const.add hp.abs).inv)
      measurable_const
  obtain ⟨x,hx⟩ := spectral_pointwise Φ onto hm zero_le_one (fun ξ => (negative_bounds p ξ).1) f
  obtain ⟨y,hy⟩ := spectral_pointwise Φ onto
    ((Complex.continuous_ofReal.measurable.comp hp).mul hm) zero_le_one
    (fun ξ => (negative_bounds p ξ).2) f
  have he : spectralGraph Φ p x y := by
    filter_upwards [hx,hy] with ξ hx hy
    rw [hx,hy,Pi.mul_apply,Function.comp_apply,mul_assoc]
  let g := fun ξ => inner ℂ (Φ x ξ) (Φ y ξ)
  have hi : Integrable g μ := L2.integrable_inner (𝕜:=ℂ) (Φ x) (Φ y)
  have heq : ∀ᵐ ξ ∂μ, (g ξ).re = p ξ * Complex.normSq (Φ x ξ) := by
    filter_upwards [he] with ξ hξ
    change (Φ y ξ * conj (Φ x ξ)).re = _
    rw [hξ,mul_assoc,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]
  have hnn : 0 ≤ᵐ[μ] fun ξ => -(g ξ).re := by
    filter_upwards [heq,hx] with ξ heq hx
    change 0 ≤ -(g ξ).re
    rw [heq,neg_nonneg]
    by_cases h : p ξ < 0
    · exact mul_nonpos_of_nonpos_of_nonneg h.le (Complex.normSq_nonneg _)
    simp [hx,negativeTest,h]
  have hz : ∫ ξ, -(g ξ).re ∂μ = 0 := by
    have h := hpos x y he
    rw [← Φ.inner_map_map x y,L2.inner_def] at h
    refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
    rw [integral_neg]
    change -(∫ ξ, RCLike.re (g ξ) ∂μ) ≤ 0
    rw [integral_re hi]
    exact neg_nonpos.mpr h
  have hezero := (integral_eq_zero_iff_of_nonneg_ae hnn hi.re.neg).mp hz
  filter_upwards [hx,heq,hezero] with ξ hx heq hz
  intro hn
  change -(g ξ).re = 0 at hz
  rw [neg_eq_zero,heq] at hz
  have h₁ := (mul_eq_zero.mp hz).resolve_left hn.ne
  have h₂ : Φ x ξ = 0 := by
    rw [Complex.normSq_eq_norm_sq] at h₁
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h₁)
  rw [hx,negativeTest,if_pos hn] at h₂
  exact (mul_eq_zero.mp h₂).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))

theorem spectral_propagator_unrestricted (w : Weights (m h)) (hn : ∀ x, 0 < m h x)
    (onto : Function.Surjective Φ) (hp : Measurable p)
    (rep : ∀ x y, operator w h x y ↔ spectralGraph Φ p x y)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (hQ : Mult Φ (fun ξ => (χ (p ξ):ℂ)) Q)
    (hc : Continuous χ) (hk : HasCompactSupport χ) (hs : tsupport χ ⊆ Ioi 0) :
    ∀ t, (U t).comp Q = Helmholtz.P1S4Resolvent.operator m χ h t := by
  let e := fun ξ => max 0 (p ξ)
  have he : Measurable e := measurable_const.max hp
  have he₀ : ∀ ξ, 0 ≤ e ξ := fun ξ => le_max_left _ _
  have hz := spectral_nonnegative_support onto hp (fun x y hxy =>
    (operator_positive w hn h).nonnegative _ _ ((rep x y).mpr hxy))
  have hg (x y : Signal) : operator w h x y ↔ spectralGraph Φ e x y := by
    rw [rep,spectralGraph,spectralGraph]
    apply eventually_congr
    filter_upwards [hz x] with ξ hξ
    rcases lt_or_ge (p ξ) 0 with h|h
    · simp [hξ h]
    simp [e,max_eq_right h]
  have hu (t : ℝ) : Mult Φ (phase e (1*t) h) (U t) := by
    intro x
    filter_upwards [ev t x,hz x] with ξ h₁ h₂
    rcases lt_or_ge (p ξ) 0 with hh|hh
    · rw [h₁,h₂ hh,mul_zero,mul_zero]
    simp only [phase,e,max_eq_right hh] at h₁ ⊢
    exact h₁
  have hq : Mult Φ (fun ξ => (χ (e ξ):ℂ)) Q := by
    intro x
    filter_upwards [hQ x,hz x] with ξ h₁ h₂
    rcases lt_or_ge (p ξ) 0 with hh|hh
    · rw [h₁,h₂ hh,mul_zero,mul_zero]
    simpa only [e,max_eq_right hh] using h₁
  exact spectral_propagator w hn onto he he₀ hg hu hq hc hk hs

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
