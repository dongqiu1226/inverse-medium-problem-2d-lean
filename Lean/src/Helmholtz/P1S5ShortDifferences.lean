import Helmholtz.P1S5DifferenceMoment

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Only short differences are needed to transfer a full odd moment.
The estimate for large increments uses no information on the data.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data MeasureTheory Filter
set_option maxHeartbeats 1100000

variable {W F : Plane → ℝ} {n : ℕ} {j : Fin 2} {δ : ℝ}

theorem tail_bound (n : ℕ) (hδ : 0 < δ) {t : ℝ} (ht : δ < |t|) :
    (|t|^(n+2))⁻¹ ≤ ((δ^(n+2))⁻¹ + (δ^n)⁻¹) * (1+t^2)⁻¹ := by
  have h := hδ.trans ht
  have hp (k : ℕ) : (|t|^k)⁻¹ ≤ (δ^k)⁻¹ :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hδ.le ht.le k) |>
      (fun z => by simpa only [one_div] using z)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add,mul_one]
  apply add_le_add (hp _)
  rw [pow_add,← sq_abs t,mul_inv_rev,mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul]
  exact hp _

theorem Density.response_meas (hw : Density W) (n : ℕ) (j : Fin 2) :
    Measurable (response n j W) := by
  have hv := wave_continuous
  have hm := hw.measurable
  have he : Measurable (fun p : ℝ × Plane => wave (p.1*p.2 j)^(n+2) * W p.2) := by fun_prop
  exact (he.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem short_moment (hw : Density W) (hf : Density F) (hδ : 0 < δ)
    (hm : Moment n j F)
    (hs : ∀ t, |t| ≤ δ → response n j W t ≤ response n j F t) : Moment n j W := by
  let A := (2:ℝ)^(n+2) * ∫ ξ, W ξ
  let C := (δ^(n+2))⁻¹ + (δ^n)⁻¹
  have ha : 0 ≤ A := mul_nonneg (by positivity) (integral_nonneg hw.nonneg)
  have hc : 0 ≤ C := by unfold C; positivity
  apply (hw.response_iff n j).mpr
  have hi := (hf.response_iff n j).mp hm
  have ht := integrable_inv_one_add_sq.const_mul (C*A)
  have he := hw.response_meas n j
  refine (hi.add ht).mono' (by fun_prop) ?_
  filter_upwards with t
  change ‖(|t|^(n+2))⁻¹ * response n j W t‖ ≤
    (|t|^(n+2))⁻¹ * response n j F t + C*A*(1+t^2)⁻¹
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (hw.response_pos _ _ _))]
  rcases le_or_gt |t| δ with h|h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hs t h) (by positivity))
      (by positivity)
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hf.response_pos _ _ _)) ?_
  rw [mul_right_comm C A]
  exact mul_le_mul (tail_bound n hδ h) (hw.response_le _ _ _)
    (hw.response_pos _ _ _) (by unfold C; positivity)

#print axioms tail_bound
#print axioms Density.response_meas
#print axioms short_moment
end Helmholtz.P1S5Gain
end
