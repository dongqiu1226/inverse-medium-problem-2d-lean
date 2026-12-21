import Helmholtz.P1S5Fraction

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Fubini equivalence for a nonnegative frequency density. The response
is an actual integral of the norm of a finite-difference multiplier.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data MeasureTheory Filter
set_option maxHeartbeats 1200000

structure Density (W : Plane → ℝ) : Prop where
  nonneg : ∀ ξ, 0 ≤ W ξ
  measurable : Measurable W
  integrable : Integrable W

def response (n : ℕ) (j : Fin 2) (W : Plane → ℝ) (t : ℝ) :=
  ∫ ξ : Plane, wave (t*ξ j)^(n+2) * W ξ

def joint (n : ℕ) (j : Fin 2) (W : Plane → ℝ) (p : ℝ × Plane) :=
  oscillation n p.1 (p.2 j) * W p.2

def Moment (n : ℕ) (j : Fin 2) (W : Plane → ℝ) : Prop :=
  Integrable (fun ξ : Plane => |ξ j|^(n+1) * W ξ)

variable {W : Plane → ℝ} (hw : Density W) (n : ℕ) (j : Fin 2)
include hw

theorem Density.joint_meas : Measurable (joint n j W) := by
  have hc := wave_continuous
  have hm := hw.measurable
  unfold joint oscillation
  fun_prop

theorem Density.wave_int (t : ℝ) : Integrable (fun ξ : Plane => wave (t*ξ j)^(n+2) * W ξ) := by
  have hc := wave_continuous
  apply hw.integrable.bdd_mul (c:=(2:ℝ)^(n+2)) (by fun_prop)
  filter_upwards with ξ
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (wave_nonneg _) _)]
  exact pow_le_pow_left₀ (wave_nonneg _) (wave_bound _) _

theorem Density.response_pos (t : ℝ) : 0 ≤ response n j W t :=
  integral_nonneg (fun ξ => mul_nonneg (pow_nonneg (wave_nonneg _) _) (hw.nonneg ξ))

theorem Density.response_le (t : ℝ) :
    response n j W t ≤ 2^(n+2) * ∫ ξ, W ξ := by
  rw [← integral_const_mul]
  exact integral_mono (hw.wave_int n j t) (hw.integrable.const_mul _)
    (fun ξ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wave_nonneg _) (wave_bound _) _)
      (hw.nonneg ξ))

theorem Density.joint_norm (t : ℝ) (ξ : Plane) :
    ‖joint n j W (t,ξ)‖ = joint n j W (t,ξ) := by
  rw [Real.norm_eq_abs,abs_of_nonneg]
  exact mul_nonneg (div_nonneg (pow_nonneg (wave_nonneg _) _) (by positivity)) (hw.nonneg ξ)

theorem Density.moment_iff :
    Moment n j W ↔ Integrable (joint n j W) (volume.prod volume) := by
  have he (ξ : Plane) : (∫ t, ‖joint n j W (t,ξ)‖) = κ n * (|ξ j|^(n+1) * W ξ) := by
    simp_rw [hw.joint_norm,joint]
    rw [integral_mul_const,oscillation_integral]
    ring
  rw [integrable_prod_iff' (hw.joint_meas n j).aestronglyMeasurable]
  simp_rw [he]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (κ_pos n).ne')]
  exact ⟨fun h => ⟨Eventually.of_forall fun ξ => (oscillation_int n (ξ j)).mul_const (W ξ),h⟩,
    fun h => h.2⟩

theorem Density.response_iff :
    Moment n j W ↔ Integrable (fun t => (|t|^(n+2))⁻¹ * response n j W t) := by
  have he (t : ℝ) (ξ : Plane) : joint n j W (t,ξ) =
      (|t|^(n+2))⁻¹ * (wave (t*ξ j)^(n+2) * W ξ) := by
    simp only [joint,oscillation,div_eq_inv_mul,mul_assoc]
  have hh (t : ℝ) : (∫ ξ, ‖joint n j W (t,ξ)‖) = (|t|^(n+2))⁻¹ * response n j W t := by
    simp_rw [hw.joint_norm,he]
    exact integral_const_mul _ _
  rw [hw.moment_iff,integrable_prod_iff (hw.joint_meas n j).aestronglyMeasurable]
  simp_rw [hh,he]
  exact ⟨fun h => h.2,fun h => ⟨Eventually.of_forall fun t =>
    (hw.wave_int n j t).const_mul _,h⟩⟩

#print axioms Density.joint_meas
#print axioms Density.wave_int
#print axioms Density.response_pos
#print axioms Density.response_le
#print axioms Density.joint_norm
#print axioms Density.moment_iff
#print axioms Density.response_iff
end Helmholtz.P1S5Gain
end
