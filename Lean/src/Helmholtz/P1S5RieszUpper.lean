import Helmholtz.P1S5Singular
import Helmholtz.P1RayTests

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
On supported functions the homogeneous Riesz energy is also bounded
above by the inhomogeneous H⁻¹ᐟ² norm. Compact Fourier packets treat
the singularity at zero, where the weights are not comparable.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1RayFourier
open Helmholtz.Interfaces.RayCompactness Helmholtz.P1S5Riesz
open MeasureTheory Filter Metric Set Real FourierTransform
set_option maxHeartbeats 1100000

theorem low_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Contrast, Supported v →
      ∀ᵐ ξ ∂volume, ‖ξ‖ ≤ 1 → ‖freq v ξ‖ ≤ B * ‖half v‖ := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) 1).exists_bound_of_continuousOn
    packet_continuous.continuousOn
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro v hv
  filter_upwards [window_test (complex_supported hv)] with ξ hξ
  intro h
  change ‖(𝓕 (Complex.ofRealCLM.compLp v : State) : State) ξ‖ ≤ _
  rw [hξ]
  change ‖inner ℂ ((𝓕 (window ξ)).toLp 2) (freq v)‖ ≤ _
  rw [← probe_pairing]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((hB ξ (by simpa [mem_closedBall] using h)).trans (le_abs_self _)) (norm_nonneg _))

theorem weight_upper (ξ : Plane) (h : 1 ≤ ‖ξ‖) : weight ξ ≤ (1+2*π) * ‖ξ‖ := by
  rw [weight,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hu : 1 ≤ ‖ξ‖^2 := one_le_pow₀ h
  nlinarith only [hu,mul_nonneg pi_pos.le (sq_nonneg ‖ξ‖)]

theorem upper_point (v : Contrast) {B : ℝ} :
    ∀ᵐ ξ ∂volume, (‖ξ‖ ≤ 1 → ‖freq v ξ‖ ≤ B * ‖half v‖) →
    riesz v ξ ≤ (B*‖half v‖)^2 * localKernel ξ + (1+2*π) * ‖half v ξ‖^2 := by
  filter_upwards [half_ae v] with ξ hξ
  intro hlow
  rcases le_or_gt ‖ξ‖ 1 with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hm : ξ ∈ closedBall (0:Plane) 2 := by simpa [mem_closedBall] using h.trans (by norm_num : (1:ℝ) ≤ 2)
    rw [riesz,div_eq_mul_inv,localKernel,indicator_of_mem hm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hlow h) _) (by positivity)
  refine le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (local_nonneg _)) ?_
  rw [hξ,divide,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (zero_le_one.trans (weight_one _)),riesz,← mul_assoc,div_eq_mul_inv,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hp : 0 < weight ξ := zero_lt_one.trans_le (weight_one _)
  have hn := zero_lt_one.trans h
  rw [← div_eq_mul_inv,le_div_iff₀ hp,← div_eq_inv_mul,div_le_iff₀ hn]
  exact weight_upper _ h.le

theorem riesz_upper :
    ∃ L : ℝ, 0 < L ∧ ∀ v : Contrast, Supported v → (∫ ξ, riesz v ξ) ≤ L * ‖half v‖^2 := by
  obtain ⟨B,_,hl⟩ := low_bound
  have hi : 0 ≤ ∫ ξ, localKernel ξ := integral_nonneg local_nonneg
  refine ⟨B^2*(∫ ξ, localKernel ξ)+(1+2*π),by positivity,?_⟩
  intro v hv
  have h₁ := local_int.const_mul ((B*‖half v‖)^2)
  have h₂ := (Lp.memLp (half v)).norm.integrable_sq.const_mul (1+2*π)
  refine (integral_mono_ae (supported_riesz_integrable hv) (h₁.add h₂) ?_).trans ?_
  · filter_upwards [hl v hv,upper_point v (B:=B)] with ξ hξ he
    exact he hξ
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,← energy]
  exact le_of_eq (by ring)

#print axioms low_bound
#print axioms weight_upper
#print axioms upper_point
#print axioms riesz_upper
end Helmholtz.P1S5Gain
end
