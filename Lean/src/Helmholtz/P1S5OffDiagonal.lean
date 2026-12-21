import Helmholtz.P1S5Schur
import Helmholtz.P1S5Translation

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
Pointwise C² estimates off the diagonal imply uniform first differences,
including segments crossing the diagonal. The value on the diagonal is zero.
-/
noncomputable section
namespace Helmholtz.P1S5Kernel
open Helmholtz.Data Metric
set_option maxHeartbeats 1200000

structure Partial (C : ℝ) (A : Matrix) : Prop where
  van : ∀ x y, |A x y| ≤ C * ‖x-y‖
  smooth : ∀ x y, x ≠ y → DifferentiableAt ℝ (fun z => A z y) x
  deriv : ∀ x y, x ≠ y → ‖fderiv ℝ (fun z => A z y) x‖ ≤ C

structure Regular (C R : ℝ) (A : Matrix) : Prop where
  pos : 0 ≤ C
  radius : 0 ≤ R
  measurable : Measurable (Function.uncurry A)
  away : ∀ x y, R < ‖x-y‖ → A x y = 0
  left : Partial C A
  right : Partial C (Function.swap A)
  mixed : ∀ x y, x ≠ y →
    DifferentiableAt ℝ (fun z => fderiv ℝ (A z) y) x ∧
    ‖fderiv ℝ (fun z => fderiv ℝ (A z) y) x‖ ≤ C / ‖x-y‖

theorem step_norm (j : Fin 2) {t : ℝ} (ht : 0 < t) :
    ‖t • direction j‖ = t := by
  rw [norm_smul,dir_norm,Real.norm_eq_abs,abs_of_pos ht,mul_one]

theorem step_distance (x : Plane) (j : Fin 2) {t : ℝ} (ht : 0 < t) :
    ‖x+t • direction j-x‖ = t := by
  rw [add_sub_cancel_left,step_norm j ht]

theorem step_mem (x : Plane) (j : Fin 2) {t : ℝ} (ht : 0 < t) :
    x+t • direction j ∈ closedBall x t := by
  rw [mem_closedBall,dist_eq_norm,step_distance x j ht]

theorem mean_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Plane → E} {x : Plane} {t B : ℝ} (ht : 0 < t) (j : Fin 2)
    (h : ∀ z ∈ closedBall x t, DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z‖ ≤ B) :
    ‖g (x+t • direction j)-g x‖ ≤ B*t := by
  have he := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h z hz).1) (fun z hz => (h z hz).2)
    (mem_closedBall_self ht.le) (step_mem x j ht)
  rwa [step_distance x j ht] at he

theorem separation {x y z w : Plane} {t s : ℝ} (hz : z ∈ closedBall x t)
    (hw : w ∈ closedBall y s) : ‖x-y‖ ≤ ‖z-w‖+t+s := by
  rw [mem_closedBall] at hz hw
  rw [← dist_eq_norm,← dist_eq_norm]
  linarith only [dist_triangle x z y,dist_triangle z w y,hz,hw,dist_comm z x]

theorem step_upper (x y : Plane) (j : Fin 2) {t : ℝ} (ht : 0 < t) :
    ‖x+t • direction j-y‖ ≤ ‖x-y‖+t := by
  have h := norm_add_le (x-y) (t • direction j)
  rw [step_norm j ht,show x-y+t • direction j = x+t • direction j-y by abel] at h
  exact h

theorem Partial.step {C : ℝ} {A : Matrix} (ha : Partial C A) (hc : 0 ≤ C)
    (x y : Plane) (j : Fin 2) {t : ℝ} (ht : 0 < t) :
    |A (x+t • direction j) y - A x y| ≤ 5*C*t := by
  rcases le_or_gt ‖x-y‖ (2*t) with h|h
  · refine (abs_sub _ _).trans ?_
    linarith only [ha.van (x+t • direction j) y,ha.van x y,
      mul_le_mul_of_nonneg_left (step_upper x y j ht) hc,
      mul_le_mul_of_nonneg_left h hc]
  have hn (z : Plane) (hz : z ∈ closedBall x t) : z ≠ y := by
    rintro rfl
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hz
    linarith
  have hh := mean_step (g := fun z => A z y) (x := x) (B := C) ht j
    (fun z hz => ⟨ha.smooth z y (hn z hz),ha.deriv z y (hn z hz)⟩)
  rw [Real.norm_eq_abs] at hh
  exact hh.trans (by nlinarith)

#print axioms step_norm
#print axioms step_distance
#print axioms step_mem
#print axioms mean_step
#print axioms separation
#print axioms step_upper
#print axioms Partial.step
end Helmholtz.P1S5Kernel
end
