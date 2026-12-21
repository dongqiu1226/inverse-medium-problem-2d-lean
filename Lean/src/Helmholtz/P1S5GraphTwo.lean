import Helmholtz.P1S5Pure
import Helmholtz.P1S5SecondMoment
import Helmholtz.P1S5Move

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659, 1672–1678.
Schur estimates for equal-step second differences give the actual
L² to H² gain for the polar remainder.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel Helmholtz.P1S5Polar MeasureTheory
set_option maxHeartbeats 1100000

variable {A : Matrix} {C R t : ℝ} {v : Contrast}

theorem double_bound (ha : Regular C R A) (he : Estimates C (Function.uncurry A))
    (j : Fin 2) (ht : 0 < t) (ht' : t ≤ 1) :
    Bound (cover C R) (diff j t (diff j t A)) := by
  refine bound_of_cover ha.pos ha.radius (diff_meas (diff_meas ha.measurable j t) j t)
    (fun x y h => diff_away (diff_away ha.away j ht ht') j ht ht' x y (by linarith)) ?_
  intro x y hxy
  have h : diff j t (diff j t A) x y = t⁻¹*(t⁻¹*pureStep A x y j t) := by
    simp only [diff,pureStep,mul_sub]
  rw [h,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr ht)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pure_bound ha he j ht hxy) (inv_pos.mpr ht).le) (inv_pos.mpr ht).le).trans ?_
  rw [mul_comm (80*C/‖x-y‖*t),inv_mul_cancel_left₀ ht.ne',
    mul_comm (80*C/‖x-y‖),inv_mul_cancel_left₀ ht.ne']
  have hc := ha.pos
  have hr := ha.radius
  exact le_add_of_nonneg_left (by positivity)

theorem kernel_repeated (ha : Regular C R A) (he : Estimates C (Function.uncurry A))
    (hv : Supported v) : Repeated (ha.bound.act v) (M (cover C R)*‖v‖) := by
  have hi := (show Inside 1 v from hv).integrable
  intro j t ht ht'
  have h₁ := ha.first j t ht ht'
  have h₂ := double_bound ha he j ht ht'
  exact ⟨h₁.act v,h₂.act v,h₁.l1 hi,h₂.l1 hi,h₂.small v,
    ha.bound.translation h₁ v,h₁.translation h₂ v⟩

theorem kernel_two (ha : Regular C R A) (he : Estimates C (Function.uncurry A))
    (hv : Supported v) : Integrable (power 4 (freq (ha.bound.act v))) :=
  repeated_power (ha.bound.l1 (show Inside 1 v from hv).integrable) (kernel_repeated ha he hv)

#print axioms double_bound
#print axioms kernel_repeated
#print axioms kernel_two
end Helmholtz.P1S5Gain
end
