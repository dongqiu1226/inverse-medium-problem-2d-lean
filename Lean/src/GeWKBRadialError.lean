import GeWKBFlatDerivative

/-!
Lemma 5.2, line 1526. Classification C.
Extract identical constants on the source collar for the free value
and its radial derivative. The fixed-order remainders have not been
differentiated.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {H : Cylinder} {k r a C : ℝ}

theorem flatPrincipal_pos (hr : 0 < r) : 0 < flatPrincipal r := by
  rw [flat_principal_eq hr]
  positivity

theorem geometry_decrease (ha : 0 < a) (hr : a ≤ r) :
    flatPrincipal r/r^2 ≤ flatPrincipal a/a^2 := by
  have ht := ha.trans_le hr
  have hu : flatPrincipal r ≤ flatPrincipal a := by
    rw [flat_principal_eq ht,flat_principal_eq ha,← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr (by positivity)))
  exact (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (flatPrincipal_pos ha).le (pow_pos ha 2)
      (pow_le_pow_left₀ ha.le hr 2))

theorem freeRay_deriv (h : TwoOrders H) (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (freeRay H k) (-(k:ℂ)*(hankelScale k * H 1 (k*r))) r := by
  have ht := ((h.1 _ (mul_pos hk hr)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).const_mul k)).const_mul (hankelScale k)
  refine ht.congr_deriv ?_
  simp only [ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,
    Complex.real_smul,mul_one]
  ring

theorem scaled_hankel (hk : 0 < k) (hr : 0 < r) {ν : ℕ}
    (h : ‖H ν (k*r) - hankelFirst ν (k*r)‖ ≤ C*hankelRoot (k*r)/(k*r)^2) :
    ‖hankelScale k * H ν (k*r) - hankelScale k * hankelFirst ν (k*r)‖ ≤
      C*(flatPrincipal r/r^2)/k^2 := by
  rw [← mul_sub,norm_mul,hankel_scale_norm]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [← scale_root hk hr]
  field_simp
  <;> ring

theorem free_value (hk : 0 < k) (hr : 0 < r)
    (h : ‖H 0 (k*r)-hankelFirst 0 (k*r)‖ ≤ C*hankelRoot (k*r)/(k*r)^2) :
    ‖flatRay k r - freeRay H k r‖ ≤ C*(flatPrincipal r/r^2)/k^2 := by
  rw [freeRay,norm_sub_rev,← hankel_zero hk hr]
  exact scaled_hankel hk hr h

theorem free_slope (hH : TwoOrders H) (hk : 0 < k) (hr : 0 < r)
    (h : ‖H 1 (k*r)-hankelFirst 1 (k*r)‖ ≤ C*hankelRoot (k*r)/(k*r)^2) :
    ‖deriv (flatRay k) r - deriv (freeRay H k) r‖ ≤
      (C+1)*(flatPrincipal r/r^2)/k := by
  have hh := mul_le_mul_of_nonneg_left (scaled_hankel hk hr h) hk.le
  have he : ‖derivativeModel k r - deriv (freeRay H k) r‖ ≤
      C*(flatPrincipal r/r^2)/k := by
    rw [(freeRay_deriv hH hk hr).deriv,← hankel_one hk hr,← mul_sub,norm_mul,
      norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,norm_sub_rev]
    exact hh.trans_eq (by field_simp)
  rw [(flatRay_deriv hk hr).deriv,add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add he le_rfl).trans ?_)
  rw [flatTail_norm hk hr]
  have ht := flatPrincipal_pos hr
  field_simp
  <;> nlinarith

#print axioms flatPrincipal_pos
#print axioms geometry_decrease
#print axioms freeRay_deriv
#print axioms scaled_hankel
#print axioms free_value
#print axioms free_slope
end Helmholtz.Paper.WKB
end
