import Helmholtz.P1S5PolarRegular
import Helmholtz.P1S5Bounded

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659, 1672–1678.
Only the repeated differences on each coordinate axis are required for
a full H² bound. Near the diagonal use the first-difference estimate,
so no point value of the derivative on the diagonal is needed.
-/
noncomputable section
namespace Helmholtz.P1S5Kernel
open Helmholtz.Data Helmholtz.P1S5Polar Metric
set_option maxHeartbeats 1300000

def pureStep (A : Matrix) (x y : Plane) (j : Fin 2) (t : ℝ) :=
  let X := x+t • direction j
  (A (X+t • direction j) y - A X y) - (A X y - A x y)

variable {C R t : ℝ} {A : Matrix} {x y : Plane}

theorem gradient_step (he : Estimates C (Function.uncurry A)) (hc : 0 ≤ C)
    (j : Fin 2) (ht : 0 < t) (hf : 8*t < ‖x-y‖)
    {z : Plane} (hz : z ∈ closedBall x t) :
    ‖fderiv ℝ (Function.uncurry A) (z+t • direction j,y) -
      fderiv ℝ (Function.uncurry A) (z,y)‖ ≤ 2*C / ‖x-y‖ * t := by
  refine mean_step (g:=fun w => fderiv ℝ (Function.uncurry A) (w,y)) ht j ?_
  intro w hw
  have hp : 0 < ‖x-y‖ := by linarith
  have hh : ‖x-y‖ ≤ 2 * ‖w-y‖ := by
    rw [mem_closedBall] at hw hz
    rw [← dist_eq_norm,← dist_eq_norm]
    rw [← dist_eq_norm] at hf
    linarith only [hf,ht,hz,hw,dist_triangle x z y,dist_triangle z w y,dist_comm z x,dist_comm w z]
  have hn : w ≠ y := norm_sub_pos_iff.mp (by linarith)
  have hj := he.jets (w,y) hn
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry A)) (w,y) :=
    hj.1.fderiv_right (by norm_num)
  have hm := (hd.differentiableAt (by simp)).hasFDerivAt.comp w
    (f:=fun a => (a,y)) (hasFDerivAt_prodMk_left _ _)
  refine ⟨hm.differentiableAt,?_⟩
  change ‖fderiv ℝ (fderiv ℝ (Function.uncurry A) ∘ fun a => (a,y)) w‖ ≤ _
  rw [hm.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Plane Plane)).trans
      (hj.2.2.trans ?_))
  change C / ‖y-w‖ ≤ _
  rw [norm_sub_rev,div_le_div_iff₀ (norm_sub_pos_iff.mpr hn) hp]
  linarith only [mul_le_mul_of_nonneg_left hh hc]

theorem pure_far (he : Estimates C (Function.uncurry A)) (hc : 0 ≤ C)
    (j : Fin 2) (ht : 0 < t) (hf : 8*t < ‖x-y‖) :
    |pureStep A x y j t| ≤ (2*C / ‖x-y‖ * t)*t := by
  let g := fun z => A (z+t • direction j) y - A z y
  have h (z : Plane) (hz : z ∈ closedBall x t) :
      DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z‖ ≤ 2*C / ‖x-y‖ * t := by
    have hlo : ‖x-y‖ ≤ ‖z-y‖+t := by
      have h := separation hz (show y ∈ closedBall y (0:ℝ) from mem_closedBall_self le_rfl)
      linarith
    have hn : z ≠ y := norm_sub_pos_iff.mp (by linarith)
    have hn' : z+t • direction j ≠ y := norm_sub_pos_iff.mp (by
      linarith [shift_lower z y j ht])
    have h₁ := left_deriv ((he.jets (z+t • direction j,y) hn').1.differentiableAt (by simp))
    have h₂ := left_deriv ((he.jets (z,y) hn).1.differentiableAt (by simp))
    have hm := (h₁.comp z (f:=fun a => a+t • direction j)
      ((hasFDerivAt_id z).add_const _)).sub h₂
    have hu : HasFDerivAt g (((fderiv ℝ (Function.uncurry A) (z+t • direction j,y)) -
        fderiv ℝ (Function.uncurry A) (z,y)).comp InL) z := by
      exact hm
    refine ⟨hu.differentiableAt,?_⟩
    rw [hu.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Plane Plane)).trans
        (gradient_step he hc j ht hf hz))
  exact (Real.norm_eq_abs _).symm.trans_le (mean_step ht j h)

theorem pure_bound (ha : Regular C R A) (he : Estimates C (Function.uncurry A))
    (j : Fin 2) (ht : 0 < t) (hn : x ≠ y) :
    |pureStep A x y j t| ≤ (80*C/‖x-y‖*t)*t := by
  have hp := norm_sub_pos_iff.mpr hn
  rcases lt_or_ge (8*t) ‖x-y‖ with h|h
  · exact (pure_far he ha.pos j ht h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by linarith only [ha.pos]) hp.le) ht.le) ht.le)
  have hb : |pureStep A x y j t| ≤ 10*C*t := by
    unfold pureStep
    refine (abs_sub _ _).trans ?_
    linarith only [ha.left.step ha.pos x y j ht,ha.left.step ha.pos (x+t • direction j) y j ht]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp]
  exact (mul_le_mul hb h hp.le (by have := ha.pos; positivity)).trans_eq (by ring)

#print axioms gradient_step
#print axioms pure_far
#print axioms pure_bound
end Helmholtz.P1S5Kernel
end
