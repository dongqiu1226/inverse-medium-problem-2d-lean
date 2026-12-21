import Helmholtz.P1S5OffDiagonal

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
A mixed second difference is bounded by C/ρ. Far from the diagonal
apply the mean value theorem twice. In the near region take a first
difference only in the direction with the shorter step.
-/
noncomputable section
namespace Helmholtz.P1S5Kernel
open Helmholtz.Data Metric
set_option maxHeartbeats 1500000

def increment (A : Matrix) (x y : Plane) (i j : Fin 2) (t s : ℝ) :=
  (A (x+t • direction i) (y+s • direction j) - A x (y+s • direction j)) -
    (A (x+t • direction i) y - A x y)

variable {C R t s : ℝ} {A : Matrix} {x y : Plane}

theorem Regular.far (ha : Regular C R A) (i j : Fin 2) (ht : 0 < t) (hs : 0 < s)
    (hf : 4*(t+s) < ‖x-y‖) :
    |increment A x y i j t s| ≤ (2*C / ‖x-y‖ * t)*s := by
  let X := x+t • direction i
  let g := fun w => A X w - A x w
  have hp : 0 < ‖x-y‖ := by linarith
  have hl (z w : Plane) (hz : z ∈ closedBall x t) (hw : w ∈ closedBall y s) :
      z ≠ w ∧ ‖x-y‖ ≤ 2*‖z-w‖ := by
    have h : ‖x-y‖ ≤ 2*‖z-w‖ := by linarith only [separation hz hw,hf,ht,hs]
    exact ⟨sub_ne_zero.mp (norm_pos_iff.mp (by linarith)),h⟩
  have h (w : Plane) (hw : w ∈ closedBall y s) :
      DifferentiableAt ℝ g w ∧ ‖fderiv ℝ g w‖ ≤ 2*C / ‖x-y‖ * t := by
    have hX : DifferentiableAt ℝ (A X) w :=
      ha.right.smooth w X (hl _ _ (step_mem x i ht) hw).1.symm
    have hx : DifferentiableAt ℝ (A x) w :=
      ha.right.smooth w x (hl _ _ (mem_closedBall_self ht.le) hw).1.symm
    have he : HasFDerivAt g (fderiv ℝ (A X) w - fderiv ℝ (A x) w) w :=
      hX.hasFDerivAt.sub hx.hasFDerivAt
    refine ⟨he.differentiableAt,?_⟩
    rw [he.fderiv]
    refine mean_step (g := fun z => fderiv ℝ (A z) w) ht i ?_
    intro z hz
    obtain ⟨hne,hb⟩ := hl _ _ hz hw
    obtain ⟨hd,hc⟩ := ha.mixed z w hne
    refine ⟨hd,hc.trans ?_⟩
    rw [div_le_div_iff₀ (norm_sub_pos_iff.mpr hne) hp]
    linarith only [mul_le_mul_of_nonneg_left hb ha.pos]
  exact (Real.norm_eq_abs _).symm.trans_le (mean_step hs j h)

theorem Regular.near (ha : Regular C R A) (i j : Fin 2) (ht : 0 < t) (hs : 0 < s)
    (hf : ‖x-y‖ ≤ 4*(t+s)) :
    |increment A x y i j t s| * ‖x-y‖ ≤ (80*C*t)*s := by
  rcases le_total t s with h|h
  · have hb : |increment A x y i j t s| ≤ 10*C*t := by
      unfold increment
      refine (abs_sub _ _).trans ?_
      linarith only [ha.left.step ha.pos x y i ht,
        ha.left.step ha.pos x (y+s • direction j) i ht]
    have hh := mul_le_mul hb (by linarith : ‖x-y‖ ≤ 8*s) (norm_nonneg _)
      (by have := ha.pos; positivity)
    exact hh.trans_eq (by ring)
  have hb : |increment A x y i j t s| ≤ 10*C*s := by
    have he : increment A x y i j t s =
        (A (x+t • direction i) (y+s • direction j) - A (x+t • direction i) y) -
        (A x (y+s • direction j) - A x y) := by unfold increment;ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    have h₁ := ha.right.step ha.pos y x j hs
    have h₂ := ha.right.step ha.pos y (x+t • direction i) j hs
    simp only [Function.swap] at h₁ h₂
    linarith only [h₁,h₂]
  have hh := mul_le_mul hb (by linarith : ‖x-y‖ ≤ 8*t) (norm_nonneg _)
    (by have := ha.pos; positivity)
  exact hh.trans_eq (by ring)

theorem Regular.increment_bound (ha : Regular C R A) (i j : Fin 2)
    (ht : 0 < t) (hs : 0 < s) (hne : x ≠ y) :
    |increment A x y i j t s| ≤ (80*C/‖x-y‖*t)*s := by
  have hp := norm_sub_pos_iff.mpr hne
  rcases lt_or_ge (4*(t+s)) ‖x-y‖ with h|h
  · exact (ha.far i j ht hs h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by linarith only [ha.pos]) hp.le) ht.le) hs.le)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp]
  exact ha.near i j ht hs h

#print axioms Regular.far
#print axioms Regular.near
#print axioms Regular.increment_bound
end Helmholtz.P1S5Kernel
end
