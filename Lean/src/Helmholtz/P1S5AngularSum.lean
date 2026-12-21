import Helmholtz.Data

/-!
Class C. Lemma 5.9, source/main.tex 3082–3103.
Uniform summability for one sign of the angular Fourier projection.
Use the telescoping resolvent 1/(1+hℓ). The zero mode is absent.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open Finset

def mode (σ : Bool) (n : ℕ) : ℤ := if σ then (n:ℤ)+1 else -((n:ℤ)+1)
def W (h : ℝ) (n : ℕ) := 1 + (h*((n:ℝ)+1))^2
def V (h : ℝ) (n : ℕ) := (1+h*n)⁻¹

theorem mode_inj (σ : Bool) : Function.Injective (mode σ) := by
  intro n m he
  cases σ <;> simp [mode] at he <;> omega

theorem mode_ne (σ : Bool) (n : ℕ) : mode σ n ≠ 0 := by
  cases σ <;> simp [mode] <;> omega

theorem mode_norm (σ : Bool) (n : ℕ) : ‖(mode σ n : ℂ)‖ = n+1 := by
  have h : ‖((n:ℂ)+1)‖ = (n:ℝ)+1 := by
    simpa using Complex.norm_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)
  cases σ
  · change ‖((-((n:ℤ)+1) : ℤ) : ℂ)‖ = _
    rw [Int.cast_neg,norm_neg]
    simpa using h
  simp [mode,h]

theorem weight_pos (h : ℝ) (n : ℕ) : 0 < W h n := by unfold W; positivity

theorem telescope {h : ℝ} (hh : 0 < h) (n : ℕ) :
    h * (W h n)⁻¹ ≤ 2 * (V h n - V h (n+1)) := by
  unfold V W
  push_cast
  have e : (1+h*n)⁻¹-(1+h*((n:ℝ)+1))⁻¹ =
      h/((1+h*n)*(1+h*((n:ℝ)+1))) := by field_simp;ring
  rw [e,← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : (1+h*n)*(1+h*((n:ℝ)+1)) ≤ 2 * (1+(h*((n:ℝ)+1))^2) := by
    refine (mul_le_mul_of_nonneg_right (by linarith :
      1+h*(n:ℝ) ≤ 1+h*((n:ℝ)+1)) (by positivity)).trans ?_
    nlinarith only [sq_nonneg (1-h*((n:ℝ)+1))]
  linarith only [mul_le_mul_of_nonneg_left hs hh.le]

theorem inverse_sum {h : ℝ} (hh : 0 < h) (N : ℕ) :
    (∑ n ∈ range N, (W h n)⁻¹) ≤ 2/h := by
  rw [le_div_iff₀ hh,mul_comm,mul_sum]
  refine (sum_le_sum (fun n _ => telescope hh n)).trans ?_
  rw [← mul_sum,sum_range_sub']
  have hv : 0 ≤ V h N := by unfold V; positivity
  rw [show V h 0 = 1 by simp [V]]
  linarith

#print axioms mode_inj
#print axioms mode_ne
#print axioms mode_norm
#print axioms weight_pos
#print axioms telescope
#print axioms inverse_sum
end Helmholtz.P1S5Angular
end
