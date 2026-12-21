import Helmholtz.P1S5OffDiagonal

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
A single integrable majorant for the kernel, the first differences, and
the mixed differences. The cutoff radius increases by two.
-/
noncomputable section
namespace Helmholtz.P1S5Kernel
open Helmholtz.Data Metric MeasureTheory Set
set_option maxHeartbeats 1200000

def cover (C R : ℝ) : Plane → ℝ :=
  (closedBall (0:Plane) (R+2)).indicator (fun z => C*(R+5) + 80*C/‖z‖)

theorem cover_int (C R : ℝ) : Integrable (cover C R) := by
  have h : LocallyIntegrable (fun x : Plane => ‖x‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by simp [Plane]) (by simp [Plane]) ?_ continuous_norm.measurable.inv.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity),one_mul,Real.rpow_neg_one]
  have hk := isCompact_closedBall (0:Plane) (R+2)
  refine (integrable_indicator_iff measurableSet_closedBall).mpr ?_
  simp only [div_eq_mul_inv]
  exact (integrableOn_const hk.measure_lt_top.ne).add
    ((h.integrableOn_isCompact hk).const_mul _)

theorem cover_even (C R : ℝ) (x y : Plane) :
    cover C R (x-y) = cover C R (y-x) := by
  simp only [cover,indicator,mem_closedBall,dist_zero_right,norm_sub_rev x y]

theorem cover_nonneg {C R : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ R) (z : Plane) :
    0 ≤ cover C R z := indicator_nonneg (fun _ _ => by positivity) _

variable {C R : ℝ} {A : Matrix}

theorem bound_of_cover (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hm : Measurable (Function.uncurry A))
    (ho : ∀ x y, R+2 < ‖x-y‖ → A x y = 0)
    (hl : ∀ x y, x ≠ y → |A x y| ≤ C*(R+5) + 80*C/‖x-y‖) :
    Bound (cover C R) A := by
  refine ⟨cover_nonneg hc hr,cover_even _ _,cover_int _ _,hm,?_⟩
  intro x y hxy
  rcases le_or_gt ‖x-y‖ (R+2) with h|h
  · have hx : x-y ∈ closedBall (0:Plane) (R+2) := by simpa using h
    rw [cover,indicator_of_mem hx]
    exact hl x y hxy
  rw [ho x y h,abs_zero]
  exact cover_nonneg hc hr _

theorem Regular.bound (ha : Regular C R A) : Bound (cover C R) A := by
  have hc := ha.pos
  have hr := ha.radius
  refine bound_of_cover hc hr ha.measurable (fun x y h => ha.away x y (by linarith)) ?_
  intro x y _
  rcases le_or_gt ‖x-y‖ R with h|h
  · exact (ha.left.van x y).trans ((mul_le_mul_of_nonneg_left (by linarith : ‖x-y‖ ≤ R+5)
      hc).trans (le_add_of_nonneg_right (by positivity)))
  rw [ha.away x y h,abs_zero]
  positivity

theorem shift_lower (x y : Plane) (i : Fin 2) {t : ℝ} (ht : 0 < t) :
    ‖x-y‖ ≤ ‖x+t • direction i-y‖ + t := by
  have hh := separation (step_mem x i ht)
    (mem_closedBall_self (x := y) (le_refl (0:ℝ)))
  simpa using hh

#print axioms cover_int
#print axioms cover_even
#print axioms cover_nonneg
#print axioms bound_of_cover
#print axioms Regular.bound
#print axioms shift_lower
end Helmholtz.P1S5Kernel
end
