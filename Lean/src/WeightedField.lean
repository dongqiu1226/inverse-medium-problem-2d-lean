import RealPropagation
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Filter FourierTransform LongChain
open scoped ComplexConjugate

/-- Realize both weighted test vectors from the two quadratic moments
of the actual discarded part. Neither an L² representative nor a
pointwise Fourier decay hypothesis is supplied by the caller. -/
theorem realize_weights {β : Plane → ℂ} (hb : Continuous β)
    {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (v : Signal) {M : ℝ} (hM : 0 ≤ M)
    (int : Integrable (fun ξ => ((1+h*‖ξ‖)*‖1-β (h • ξ)‖*‖ang v ξ‖)^2))
    (cost : (∫ ξ, ((1+h*‖ξ‖)*‖1-β (h • ξ)‖*‖ang v ξ‖)^2) ≤ h*M^2) :
    ∃ g r : Signal,
      (∀ᵐ ξ ∂(volume : Measure Plane),
        g ξ = conj (1-β (h • ξ)) * (Wgt ξ:ℂ) * ang v ξ) ∧
      (∀ᵐ ξ ∂(volume : Measure Plane),
        ‖r ξ‖ = (1+h*‖ξ‖)*‖1-β (h • ξ)‖*‖ang v ξ‖) ∧
      ‖r‖ ≤ Real.sqrt h*M := by
  let R := fun ξ : Plane => (1+h*‖ξ‖)*‖1-β (h • ξ)‖*‖ang v ξ‖
  let G := fun ξ : Plane => conj (1-β (h • ξ)) * (Wgt ξ:ℂ) * ang v ξ
  have hR (ξ : Plane) : 0 ≤ R ξ := by unfold R; positivity
  have ha : Measurable (ang v) :=
    (show Measurable (fun _ : Plane => turn⁻¹) from measurable_const).smul
      ((Lp.stronglyMeasurable (FT v)).measurable.comp
        ((show Measurable (fun _ : Plane => turn⁻¹) from measurable_const).smul measurable_id))
  have hr : Measurable (fun ξ => (R ξ : ℂ)) := by
    have hc : Continuous (fun ξ : Plane => (1+h*‖ξ‖)*‖1-β (h • ξ)‖) := by fun_prop
    exact Complex.continuous_ofReal.measurable.comp (hc.measurable.mul ha.norm)
  have hg : Measurable G := by
    have hc : Continuous (fun ξ : Plane => conj (1-β (h • ξ)) * (Wgt ξ:ℂ)) := by
      unfold Wgt weight
      fun_prop
    exact hc.measurable.mul ha
  have hri : MemLp (fun ξ => (R ξ : ℂ)) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable]
    refine int.congr ?_
    filter_upwards with ξ
    exact congrArg (fun t : ℝ => t^2) (Complex.norm_of_nonneg (hR ξ)).symm
  have hgi : MemLp G 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
    refine (int.const_mul h⁻¹).mono' ((hg.norm.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (sq_nonneg _),← div_eq_inv_mul,le_div_iff₀ hh]
    have hl : Real.sqrt h*‖G ξ‖ ≤ R ξ := by
      unfold G R
      rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_of_nonneg (weight_pos ξ).le]
      refine le_trans (le_of_eq (show _ = Real.sqrt h*Wgt ξ*‖1-β (h • ξ)‖*‖ang v ξ‖ by ring)) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (scaled_weight hh hu ξ) (norm_nonneg _)) (norm_nonneg _)
    have hd := pow_le_pow_left₀ (by positivity) hl 2
    rw [mul_pow,Real.sq_sqrt hh.le,mul_comm h] at hd
    exact hd
  let r : Signal := hri.toLp _
  have hr' : ∀ᵐ ξ ∂(volume : Measure Plane), ‖r ξ‖ = R ξ := by
    filter_upwards [hri.coeFn_toLp] with ξ he
    exact (congrArg norm he).trans (Complex.norm_of_nonneg (hR ξ))
  refine ⟨hgi.toLp _,r,hgi.coeFn_toLp,hr',?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [signal_energy,mul_pow,Real.sq_sqrt hh.le]
  refine le_trans (le_of_eq ?_) cost
  apply integral_congr_ae
  filter_upwards [hr'] with ξ he
  exact congrArg (fun t : ℝ => t^2) he

def FieldMoments (L : ℝ → Op) (β : Plane → ℂ) (B C μ h : ℝ)
    (x y : Data.Medium) (D E : Data.Pattern) : Prop :=
  ∀ A : Data.Pattern, ∃ low high : Signal,
    inner ℂ A (D - E) =
      inner ℂ low (contrast x y - L h (contrast x y)) +
      inner ℂ high (contrast x y - L h (contrast x y)) ∧
    (∀ᵐ ξ ∂(volume : Measure Plane), 4*B < ‖h • ξ‖ → ang low ξ = 0) ∧
    Integrable (fun ξ => ((1+h*‖ξ‖)*‖1-β (h • ξ)‖*‖ang high ξ‖)^2) ∧
    (∫ ξ, ((1+h*‖ξ‖)*‖1-β (h • ξ)‖*‖ang high ξ‖)^2) ≤ h*(C*h^μ*‖A‖)^2

theorem contracted_of_moments {L : ℝ → Op} {β : Plane → ℂ}
    {B C μ h : ℝ} {x y : Data.Medium} {D E : Data.Pattern}
    (hb : Continuous β) (hc : 0 < C) (hh : 0 < h) (hu : h ≤ 1)
    (m : FieldMoments L β B C μ h x y D E) :
    ContractedFields L β B C μ h x y D E := by
  intro A
  obtain ⟨low,high,pair,loc,int,cost⟩ := m A
  obtain ⟨g,r,hg,hr,hs⟩ := realize_weights hb hh hu high
    (show 0 ≤ C*h^μ*‖A‖ by positivity) int cost
  exact ⟨low,high,g,r,pair,loc,hg,hr,hs⟩
end Helmholtz.Nontrapping.ShellGain
end
