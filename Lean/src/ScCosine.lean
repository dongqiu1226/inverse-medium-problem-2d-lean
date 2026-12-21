import ScMollifier
import ShellFourier

/-!
Section 4, lines 772–787. C. Exact Fourier symbol of the signed
dilation formula. The identity (2/3)(1-cos(t/2))² removes both
low moments. The frequency appearing in the estimates below is
angular frequency, multiplied by 2π relative to physicalFrame.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


def stencilMultiplier (t : ℝ) := (4 * Real.cos (t/2) - Real.cos t) / 3

theorem multiplier_defect (t : ℝ) :
    1 - stencilMultiplier t = (2/3:ℝ) * (1 - Real.cos (t/2))^2 := by
  have h := Real.cos_two_mul (t/2)
  rw [show (2:ℝ)*(t/2) = t by ring] at h
  rw [stencilMultiplier,h]
  ring

theorem half_cosine (t : ℝ) :
    0 ≤ 1 - Real.cos (t/2) ∧ 1 - Real.cos (t/2) ≤ 2 ∧
    1 - Real.cos (t/2) ≤ t^2 / 8 := by
  refine ⟨sub_nonneg.mpr (Real.cos_le_one _), by linarith [Real.neg_one_le_cos (t/2)], ?_⟩
  have h := Real.cos_two_mul (t/4)
  rw [show (2:ℝ)*(t/4) = t/2 by ring] at h
  have hb := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := t/4)) 2
  rw [sq_abs,sq_abs] at hb
  linarith [Real.sin_sq_add_cos_sq (t/4)]

theorem multiplier_quartic (t : ℝ) :
    |stencilMultiplier t - 1| ≤ 3 ∧
    |stencilMultiplier t - 1| ≤ t^4 := by
  obtain ⟨hp,hu,hs⟩ := half_cosine t
  rw [abs_sub_comm,multiplier_defect,abs_of_nonneg (by positivity)]
  constructor
  · linarith [pow_le_pow_left₀ hp hu 2]
  · linarith [pow_le_pow_left₀ hp hs 2, sq_nonneg (t^2)]

theorem multiplier_power {t a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 4) :
    |stencilMultiplier t - 1| ≤ 3 * |t|^a := by
  by_cases ht : |t| ≤ 1
  · by_cases hz : t = 0
    · subst t
      have he : stencilMultiplier 0 = 1 := by norm_num [stencilMultiplier]
      rw [he,sub_self,abs_zero]
      positivity
    have hp := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hz) ht hu
    have he : |t|^(4:ℝ) = t^4 := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,sq_abs,pow_mul]
    rw [he] at hp
    linarith [(multiplier_quartic t).2,Real.rpow_nonneg (abs_nonneg t) a]
  · linarith [(multiplier_quartic t).1,
      Real.one_le_rpow (le_of_not_ge ht) ha]

def multiplierArgument (r : ℝ) (ξ y : Plane) : ℝ :=
  2 * Real.pi * inner ℝ (r • y) ξ

theorem argument_bound {r : ℝ} (hr : 0 ≤ r) (ξ y : Plane) (hy : ‖y‖ ≤ 1) :
    |multiplierArgument r ξ y| ≤ r * ‖scaled 1 ξ‖ := by
  rw [multiplierArgument,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),
    scaled,norm_smul,Real.norm_eq_abs,mul_one,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have h := abs_real_inner_le_norm (r • y) ξ
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at h
  calc
    _ ≤ 2 * Real.pi * (r * ‖ξ‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hr hy) (norm_nonneg _))
    _ = _ := by ring


def smoothSymbol (μ : Measure Plane) (r : ℝ) (ξ : Plane) : ℝ :=
  ∫ y, stencilMultiplier (multiplierArgument r ξ y) ∂μ

theorem smooth_symbol_power {μ : Measure Plane} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hu : a ≤ 4) (ξ : Plane) :
    Integrable (fun y => stencilMultiplier (multiplierArgument r ξ y)) μ ∧
    |smoothSymbol μ r ξ - 1| ≤ 3 * r^a * ‖scaled 1 ξ‖^a := by
  have hc : Continuous (fun y => stencilMultiplier (multiplierArgument r ξ y)) := by
    unfold stencilMultiplier multiplierArgument
    fun_prop
  rw [← Real.norm_eq_abs]
  apply average_error hc.aestronglyMeasurable
  filter_upwards [hμ] with y hy
  rw [Real.norm_eq_abs]
  refine (multiplier_power ha hu).trans ?_
  have hb := Real.rpow_le_rpow (abs_nonneg _) (argument_bound hr ξ y hy) ha
  rw [Real.mul_rpow hr (norm_nonneg _)] at hb
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-- Line 787, cubic form with the high-frequency cap. -/
theorem smooth_symbol_min {μ : Measure Plane} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) (ξ : Plane) :
    |smoothSymbol μ r ξ - 1| ≤ 3 * min 1 (r^3 * ‖scaled 1 ξ‖^3) := by
  rcases le_total (1:ℝ) (r^3 * ‖scaled 1 ξ‖^3) with h | h
  · rw [min_eq_left h]
    simpa using (smooth_symbol_power hμ hr (a := 0) (by norm_num) (by norm_num) ξ).2
  · rw [min_eq_right h]
    simpa only [Real.rpow_natCast,mul_assoc] using
      (smooth_symbol_power hμ hr (a := ((3:ℕ):ℝ)) (by norm_num) (by norm_num) ξ).2

/-- The radius and gain in the actual manuscript. -/
theorem smooth_symbol_scale {μ : Measure Plane} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) {h : ℝ} (hh : 0 < h) (ξ : Plane) :
    |smoothSymbol μ (h ^ (39/40:ℝ)) ξ - 1| ≤
      3 * h ^ (2 + 7/16:ℝ) * ‖scaled 1 ξ‖^(5/2:ℝ) := by
  have ht := (smooth_symbol_power hμ (r := h ^ (39/40:ℝ)) (by positivity)
    (a := 5/2) (by norm_num) (by norm_num) ξ).2
  rw [← Real.rpow_mul hh.le,show (39/40:ℝ)*(5/2) = 2 + 7/16 by norm_num] at ht
  exact ht

#print axioms multiplier_defect
#print axioms half_cosine
#print axioms multiplier_quartic
#print axioms multiplier_power
#print axioms argument_bound
#print axioms smooth_symbol_power
#print axioms smooth_symbol_min
#print axioms smooth_symbol_scale

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
