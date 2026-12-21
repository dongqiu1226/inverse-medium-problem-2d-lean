import NextB1FirstHit

/-! A Borel half-open arclength representative on the circle. The
negative-sine branch cannot yield the excluded right endpoint. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2100000
variable {b : ℝ} {v x : Plane}

def angle (v : Plane) :=
  if 0 ≤ v 1 then Real.arccos (v 0) else -Real.arccos (v 0) + 2*π

def marked (b : ℝ) (x : Plane) := angle (b⁻¹ • x) * b

theorem angle_measurable : Measurable angle := by
  have hc : Continuous (fun v : Plane => v 0) := by fun_prop
  have hd : Continuous (fun v : Plane => v 1) := by fun_prop
  have ht := (Real.continuous_arccos.comp hc).measurable
  exact ht.ite (measurableSet_le measurable_const hd.measurable)
    (ht.neg.add measurable_const)

theorem marked_measurable (b : ℝ) : Measurable (marked b) :=
  (angle_measurable.comp ((continuous_const (y := b⁻¹)).smul (continuous_id (X := Plane))).measurable).mul (measurable_const (a := b))

theorem angle_spec (hv : ‖v‖ = 1) :
    angle v ∈ Ico 0 (2*π) ∧ radial (angle v) = v := by
  have hs : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq v
    rw [hv,PiLp.inner_apply,Fin.sum_univ_two] at h
    simpa [Real.inner_apply,sq] using h
  have hlo : -1 ≤ v 0 := by nlinarith [sq_nonneg (v 1)]
  have hhi : v 0 ≤ 1 := by nlinarith [sq_nonneg (v 1)]
  have hc := Real.cos_arccos hlo hhi
  have hh : Real.sin (Real.arccos (v 0)) = |v 1| := by
    rw [Real.sin_arccos,show 1-v 0 ^ 2 = v 1 ^ 2 by linarith,Real.sqrt_sq_eq_abs]
  have hr := Real.arccos_le_pi (v 0)
  have hl := Real.arccos_nonneg (v 0)
  by_cases hp : 0 ≤ v 1
  · rw [angle,if_pos hp]
    refine ⟨⟨hl,by linarith [Real.pi_pos]⟩,?_⟩
    ext i
    fin_cases i <;> simp [radial,PiLp.single_apply,hc,hh,abs_of_nonneg hp]
  have hm := lt_of_not_ge hp
  have hpos : 0 < Real.arccos (v 0) := by
    refine hl.lt_of_ne ?_
    intro he
    rw [← he,Real.sin_zero,abs_of_neg hm] at hh
    linarith
  rw [angle,if_neg hp]
  refine ⟨⟨by linarith [Real.pi_pos],by linarith⟩,?_⟩
  ext i
  fin_cases i <;> simp [radial,PiLp.single_apply,Real.cos_add_two_pi,
    Real.sin_add_two_pi,hc,hh,abs_of_neg hm]

theorem marked_spec (hb : 0 < b) (hx : ‖x‖ = b) :
    marked b x ∈ Ico 0 (2*π*b) ∧ boundaryPoint b (marked b x) = x := by
  have hv : ‖b⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),hx,inv_mul_cancel₀ hb.ne']
  obtain ⟨ha,he⟩ := angle_spec hv
  refine ⟨⟨mul_nonneg ha.1 hb.le,mul_lt_mul_of_pos_right ha.2 hb⟩,?_⟩
  rw [← position_eq,marked,mul_div_cancel_right₀ _ hb.ne',he,smul_inv_smul₀ hb.ne']

#print axioms angle_spec
#print axioms marked_spec
end Helmholtz.Simple.Upper.Incoming.Boundary
end
