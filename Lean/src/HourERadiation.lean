import HourEFree
import GeWKBCollar

/-! Sommerfeld radiation for a translated Hankel pole. Use the
order-one asymptotic for the derivative. The angular correction to
the radial derivative is controlled independently of the frequency. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Set Filter MeasureTheory
open scoped Real Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Concentration.BTwo (derivative_bound)
open Helmholtz.Paper.WKB (freesource freeRay hankelScale TwoOrders hankelFirst
  hankelRoot wave_quarter freeRay_deriv radialDist dist_first)
open Helmholtz.Simple.PhaseLift (wave wave_add wave_norm)
open Helmholtz.WaveWindow.Control (traverse traverse_deriv traverse_zero)
set_option maxHeartbeats 2400000

variable {H : Helmholtz.Radial.Profile} {k r t c : ℝ} {x y : Plane}

def mainHankelE (ν : ℕ) (t : ℝ) :=
  (hankelRoot t:ℂ)*Helmholtz.Simple.PhaseLift.wave (t - (ν:ℝ)*π/2 - π/4)

theorem mainHankelE_bound (ht : 1 ≤ t) (ν : ℕ) : ‖mainHankelE ν t‖ ≤ 1 := by
  have ht' := zero_lt_one.trans_le ht
  have hp : 2 ≤ π*t := by nlinarith [Real.pi_gt_three]
  rw [mainHankelE,norm_mul,wave_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ hankelRoot t by unfold hankelRoot; positivity)]
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact (div_le_one (by positivity)).mpr hp⟩

theorem mainHankelE_step (t : ℝ) :
    mainHankelE 1 t * Complex.I = mainHankelE 0 t := by
  unfold mainHankelE
  simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,zero_div,sub_zero]
  rw [mul_assoc,← wave_quarter,← wave_add]
  congr 2
  ring

theorem hankelE_error (hc : 0 ≤ c) (ht : 1 ≤ t) {ν : ℕ} (hν : ν ≤ 1)
    (h : ‖H ν t-hankelFirst ν t‖ ≤ c*hankelRoot t/t^2) :
    ‖H ν t-mainHankelE ν t‖ ≤ (c+1)/t := by
  have ht' := zero_lt_one.trans_le ht
  have hz : hankelRoot t ≤ 1 := by
    have hh := mainHankelE_bound ht ν
    rw [mainHankelE,norm_mul,wave_norm,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ hankelRoot t by unfold hankelRoot; positivity)] at hh
    exact hh
  have h₀ : ‖H ν t-hankelFirst ν t‖ ≤ c/t := by
    exact h.trans ((div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hc hz) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hc ht' (by nlinarith)))
  let d := (4*(ν:ℝ)^2-1)/(8*t)
  have hd : |d| ≤ 1/t := by
    unfold d
    rw [abs_div,abs_of_pos (by positivity : 0 < 8*t),div_le_div_iff₀ (by positivity) ht']
    interval_cases ν <;> norm_num <;> linarith
  have he : hankelFirst ν t-mainHankelE ν t =
      mainHankelE ν t * (Complex.I*(d:ℂ)) := by
    unfold hankelFirst mainHankelE d
    ring
  have h₁ : ‖hankelFirst ν t-mainHankelE ν t‖ ≤ 1/t := by
    rw [he,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mainHankelE_bound ht ν)).trans hd
  rw [← sub_add_sub_cancel (H ν t) (hankelFirst ν t) (mainHankelE ν t)]
  exact (norm_add_le _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring))

theorem hankelE_combined (hc : 0 ≤ c) (ht : 1 ≤ t)
    (h : ∀ ν : ℕ, ν ≤ 1 → ‖H ν t-hankelFirst ν t‖ ≤ c*hankelRoot t/t^2)
    {a : ℝ} (ha : |a| ≤ 1) :
    ‖(a:ℂ)*H 1 t + Complex.I*H 0 t‖ ≤ (2*(c+1))/t + |a-1| := by
  have ht' := zero_lt_one.trans_le ht
  have h₁ := hankelE_error hc ht le_rfl (h 1 le_rfl)
  have h₀ := hankelE_error hc ht zero_le_one (h 0 zero_le_one)
  have he : (a:ℂ)*H 1 t + Complex.I*H 0 t =
      (a:ℂ)*(H 1 t-mainHankelE 1 t) + Complex.I*(H 0 t-mainHankelE 0 t) +
      ((a-1:ℝ):ℂ)*mainHankelE 1 t := by
    rw [← mainHankelE_step]
    push_cast
    linear_combination mainHankelE 1 t * Complex.I_sq
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_mul]
    exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ha).trans h₁) h₀).trans_eq
      (by ring)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (mainHankelE_bound ht _)

theorem radiusRateE (hr : 0 < ‖x-y‖) (w : Plane) :
    HasDerivAt (fun t => radialDist y (traverse x w t))
      (fderiv ℝ (radialDist y) x w) 0 := by
  have h := ((show DifferentiableAt ℝ (radialDist y) (traverse x w 0) by rw [traverse_zero]; exact dist_first hr).hasFDerivAt.comp_hasDerivAt (0:ℝ) (traverse_deriv x w))
  rw [traverse_zero] at h
  exact h

theorem radiusRateE_bound (hr : 0 < ‖x-y‖) (w : Plane) :
    |fderiv ℝ (radialDist y) x w| ≤ ‖w‖ := by
  apply derivative_bound (radiusRateE hr w)
  intro t _
  rw [traverse_zero,radialDist,radialDist]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [show traverse x w t - y - (x-y) = t • w by unfold Helmholtz.WaveWindow.Control.traverse; abel,
    norm_smul,Real.norm_eq_abs,mul_comm]

theorem radiusRateE_self (hr : 0 < ‖x-y‖) :
    fderiv ℝ (radialDist y) x (x-y) = ‖x-y‖ := by
  have he : (fun t => radialDist y (traverse x (x-y) t)) =ᶠ[𝓝 (0:ℝ)]
      fun t => (1+t)*‖x-y‖ := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ)<0)] with t ht
    have hv : traverse x (x-y) t - y = (1+t) • (x-y) := by
      rw [Helmholtz.WaveWindow.Control.traverse,add_smul,one_smul]
      abel
    rw [radialDist,hv,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+t)]
  have h := (radiusRateE hr (x-y)).congr_of_eventuallyEq he.symm
  simpa using h.unique (((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const ‖x-y‖)

theorem radiusRateE_radial (hr : 0 < ‖x-y‖) (hx : 0 < ‖x‖) :
    let a := fderiv ℝ (radialDist y) x (‖x‖⁻¹ • x)
    |a| ≤ 1 ∧ |a-1| ≤ 2*‖y‖/‖x‖ := by
  constructor
  · simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']
      using radiusRateE_bound hr (‖x‖⁻¹ • x)
  · have he : fderiv ℝ (radialDist y) x x =
        ‖x-y‖ + fderiv ℝ (radialDist y) x y := by
      rw [← radiusRateE_self hr,← map_add,sub_add_cancel]
    rw [map_smul,smul_eq_mul,← div_eq_inv_mul,div_sub_one hx.ne',abs_div,abs_of_pos hx,he]
    apply div_le_div_of_nonneg_right _ hx.le
    rw [add_sub_right_comm]
    have h := abs_norm_sub_norm_le (x-y) x
    rw [sub_right_comm,sub_self,zero_sub,norm_neg] at h
    exact (abs_add_le _ _).trans ((add_le_add h (radiusRateE_bound hr y)).trans_eq
      (two_mul _).symm)

end Helmholtz.Simple.Upper
end
