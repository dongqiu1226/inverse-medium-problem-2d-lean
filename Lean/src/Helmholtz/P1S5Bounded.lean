import Helmholtz.P1S5Mixed
import Helmholtz.P1S5Envelope
import Helmholtz.P1S5MixedPoint

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
Off-diagonal estimates imply the H⁻¹ to H¹ bound for the localized
kernel. The bound is uniform in all kernels with the same constants.
-/
noncomputable section
namespace Helmholtz.P1S5Kernel
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness Metric MeasureTheory Set
set_option maxHeartbeats 1400000

variable {C R t s : ℝ} {A : Matrix}

theorem diff_meas (hm : Measurable (Function.uncurry A)) (i : Fin 2) (t : ℝ) :
    Measurable (Function.uncurry (diff i t A)) :=
  measurable_const.mul ((hm.comp ((measurable_fst.add measurable_const).prodMk
    measurable_snd)).sub hm)

theorem diff_away (ho : ∀ x y, R < ‖x-y‖ → A x y = 0)
    (i : Fin 2) (ht : 0 < t) (ht' : t ≤ 1) (x y : Plane)
    (h : R+1 < ‖x-y‖) : diff i t A x y = 0 := by
  have hz := ho (x+t • direction i) y (by linarith only [h,ht',shift_lower x y i ht])
  rw [diff,hz,ho x y (by linarith),sub_zero,mul_zero]

theorem first_of_partial (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hm : Measurable (Function.uncurry A)) (ho : ∀ x y, R < ‖x-y‖ → A x y = 0)
    (hf : Partial C A) : First (cover C R) A := by
  intro i t ht ht'
  refine bound_of_cover hc hr (diff_meas hm i t)
    (fun x y h => diff_away ho i ht ht' x y (by linarith)) ?_
  intro x y _
  rw [diff,abs_mul,abs_of_pos (inv_pos.mpr ht)]
  refine (mul_le_mul_of_nonneg_left (hf.step hc x y i ht) (inv_pos.mpr ht).le).trans ?_
  rw [mul_comm (5*C),inv_mul_cancel_left₀ ht.ne']
  exact (by nlinarith : 5*C ≤ C*(R+5)).trans (le_add_of_nonneg_right (by positivity))

theorem Regular.first (ha : Regular C R A) : First (cover C R) A :=
  first_of_partial ha.pos ha.radius ha.measurable ha.away ha.left

theorem Regular.second (ha : Regular C R A) : First (cover C R) (Function.swap A) :=
  first_of_partial ha.pos ha.radius (ha.measurable.comp measurable_swap)
    (fun x y h => ha.away y x (by rwa [norm_sub_rev])) ha.right

theorem Regular.cross (ha : Regular C R A) (i : Fin 2) (ht : 0 < t) (ht' : t ≤ 1) :
    First (cover C R) (Function.swap (diff i t A)) := by
  intro j s hs hs'
  have hm : Measurable (Function.uncurry (Function.swap (diff i t A))) :=
    (diff_meas ha.measurable i t).comp measurable_swap
  have ho (x y : Plane) (h : R+1 < ‖x-y‖) : Function.swap (diff i t A) x y = 0 :=
    diff_away ha.away i ht ht' y x (by rwa [norm_sub_rev])
  refine bound_of_cover ha.pos ha.radius (diff_meas hm j s)
    (fun x y h => diff_away ho j hs hs' x y (by linarith)) ?_
  intro x y hxy
  have he : diff j s (Function.swap (diff i t A)) x y =
      s⁻¹*(t⁻¹ * increment A y x i j t s) := by
    simp only [diff,Function.swap,increment,mul_sub]
  rw [he,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hs),abs_of_pos (inv_pos.mpr ht),
    norm_sub_rev x y,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (ha.increment_bound i j ht hs hxy.symm)
    (by positivity : 0 ≤ s⁻¹*t⁻¹)).trans ?_
  have heq : s⁻¹*t⁻¹*(80*C/‖y-x‖*t*s) = 80*C/‖y-x‖ := by
    field_simp
  rw [heq]
  have hc := ha.pos
  have hr := ha.radius
  exact le_add_of_nonneg_left (by positivity)

theorem Regular.hminus_one (ha : Regular C R A)
    {v : Contrast} (hv : Integrable (⇑v) volume) (w : Contrast) :
    |inner ℝ w (ha.bound.act v)| ≤ 4*M (cover C R) * ‖down w‖ * ‖down v‖ :=
  ha.bound.regularize ha.first ha.second (fun i _ => ha.cross i) hv w

#print axioms diff_meas
#print axioms diff_away
#print axioms first_of_partial
#print axioms Regular.first
#print axioms Regular.second
#print axioms Regular.cross
#print axioms Regular.hminus_one
end Helmholtz.P1S5Kernel
end
