import GeRigidClock

/-!
Lemmas 5.3 and 5.9. Classification C.
Two C¹ clocks on the same parameter interval. At every t one
path is stationary at the common endpoint, including at the join.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {t : ℝ}

theorem ramp_mem (ht : t ≤ 1) : ramp t ∈ seg := by
  unfold ramp
  rcases le_total t 0 with h|h
  · simp [max_eq_right h,seg]
  rw [max_eq_left h]
  exact ⟨mul_nonneg h h,(mul_le_of_le_one_left h ht).trans ht⟩

theorem depart_clock : Clock depart := by
  refine ⟨ramp_regular.comp (show ContDiff ℝ 1 (fun t : ℝ ↦ 2*t-1) by fun_prop),?_,?_,?_,?_⟩
  · intro u hu
    exact ramp_mem (by linarith [hu.2] : 2*u-1 ≤ 1)
  · norm_num [depart,ramp]
  · norm_num [depart,ramp]
  intro u _
  rw [(depart_diff u).deriv]
  positivity

theorem arrive_clock : Clock arrive := by
  have hr : ContDiff ℝ 1 (fun t : ℝ ↦ ramp (1-2*t)) :=
    ramp_regular.comp (show ContDiff ℝ 1 (fun t : ℝ ↦ 1-2*t) by fun_prop)
  refine ⟨contDiff_const.sub hr,?_,?_,?_,?_⟩
  · intro u hu
    have hv := ramp_mem (by linarith [hu.1] : 1-2*u ≤ 1)
    exact ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩
  · norm_num [arrive,ramp]
  · norm_num [arrive,ramp]
  intro u _
  rw [(arrive_diff u).deriv]
  nlinarith [le_max_right (1-2*u) (0:ℝ)]

theorem stop_split (t : ℝ) :
    depart t = 0 ∧ deriv depart t = 0 ∨ arrive t = 1 ∧ deriv arrive t = 0 := by
  rw [(depart_diff t).deriv,(arrive_diff t).deriv]
  rcases le_total (2*t) 1 with h|h
  · left
    simp [depart,ramp,max_eq_right (sub_nonpos.mpr h)]
  · right
    simp [arrive,ramp,max_eq_right (sub_nonpos.mpr h)]

#print axioms ramp_mem
#print axioms depart_clock
#print axioms arrive_clock
#print axioms stop_split
end Helmholtz.Simple.Rigidity
end
