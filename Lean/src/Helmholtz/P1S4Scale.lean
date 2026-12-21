import Helmholtz.P1S4Uniform
import Helmholtz.P1S4Lead

/-! Lemma 4.4, C. Normalize the frozen phase by
L=1+|t|+‖z‖. Only a compact parameter range is then needed. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data
open Helmholtz.P1S4Wave Helmholtz.P1S4Radial
open scoped Real ContDiff
namespace Helmholtz.P1S4Phase

def size (t : ℝ) (z : Plane) : ℝ := 1 + ‖t‖ + ‖z‖

theorem size_pos (t : ℝ) (z : Plane) : 0 < size t z := by
  unfold size
  positivity

theorem size_neg (t : ℝ) (z : Plane) : size (-t) z = size t z := by simp [size]

def params (m : ℝ) (x z : Plane) (t : ℝ) : Parameters :=
  (((size t z)⁻¹ • z, 2*π*t / (size t z * m)),(x,m⁻¹))

theorem bounded_params {m c : ℝ} (hc : 0 < c) (hm : c ≤ m)
    (x z : Plane) (t : ℝ) :
    bounded (max (2*π/c) (c⁻¹)) (params m x z t) := by
  have hl := size_pos t z
  have hp := hc.trans_le hm
  have hv : ‖t‖ ≤ size t z := by unfold size; linarith [norm_nonneg z]
  have hw : ‖z‖ ≤ size t z := by unfold size; linarith [norm_nonneg t]
  change ‖(size t z)⁻¹ • z‖ ≤ 1 ∧ |2*π*t/(size t z*m)| ≤ _ ∧ |m⁻¹| ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hl,mul_one,
    abs_div,abs_of_pos (mul_pos hl hp),abs_mul,abs_of_pos (by positivity : 0 < 2*π),
    abs_of_pos (inv_pos.mpr hp)]
  refine ⟨hw,le_trans ?_ (le_max_left _ _),
    (inv_anti₀ hc hm).trans (le_max_right _ _)⟩
  rw [← Real.norm_eq_abs,div_le_div_iff₀ (by positivity) hc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hv hm hc.le hl.le) (by positivity)

theorem phase_scale {m : ℝ} (hm : 0 < m) (x z ξ : Plane) (t : ℝ) :
    exponential (params m x z t).1.1 (params m x z t).1.2 (size t z) ξ =
      phase t (‖ξ‖^2/m) * osc z ξ := by
  have hl := size_pos t z
  unfold exponential phase osc
  rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
  dsimp only [params]
  rw [real_inner_smul_left]
  congr 3
  field_simp
  ring

theorem lead_scale (b : ShortSymbol.Symbol) (χ : ℝ → ℝ) {m : ℝ} (hm : 0 < m)
    (x z : Plane) (t : ℝ) :
    lead b χ m x z t = scalar * ∫ ξ, data b χ (params m x z t) ξ *
      exponential (params m x z t).1.1 (params m x z t).1.2 (size t z) ξ := by
  unfold lead wave
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  rw [phase_scale hm x]
  simp only [factor,data,params,div_eq_mul_inv]
  ring

theorem gradient_scale (m : ℝ) (x z ξ : Plane) (t : ℝ) :
    velocity (params m x z t).1.1 (params m x z t).1.2 ξ =
      (size t z)⁻¹ • (z - (2*π*t) • ((2/m) • ξ)) := by
  simp only [velocity,params,smul_sub,smul_smul]
  congr 2
  simp only [div_eq_mul_inv,mul_inv]
  ring

#print axioms size_pos
#print axioms size_neg
#print axioms bounded_params
#print axioms phase_scale
#print axioms lead_scale
#print axioms gradient_scale
end Helmholtz.P1S4Phase
end
