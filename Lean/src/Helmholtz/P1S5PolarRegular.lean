import Helmholtz.P1S5ProfileBounds

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
The same constant applies to all localized kernels of a bounded polar
family. The diagonal is handled by continuity, without differentiating
the Euclidean norm at zero.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Helmholtz.Data Helmholtz.P1S5Kernel Filter
open scoped Topology
set_option maxHeartbeats 1200000

variable {B R C : ℝ} {F : Polar → ℝ}

theorem Estimates.continuous (he : Estimates C (kernel F)) :
    Continuous (kernel F) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.1 = p.2
  · rw [ContinuousAt,kernel_diag hp]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h0 : radius p = 0 := by simp [radius,hp]
    have ht := (radius_cont.tendsto p).const_mul C
    rw [h0,mul_zero] at ht
    apply squeeze_zero (fun q => norm_nonneg _) _ ht
    intro q
    rw [Real.norm_eq_abs]
    exact he.size q
  exact (he.jets p hp).1.continuousAt

theorem Estimates.regular (he : Estimates C (kernel F)) (hc : 0 ≤ C)
    (hf : Profile B R F) (hr : 0 ≤ R) :
    Regular C R (Function.curry (kernel F)) := by
  have hd (x y : Plane) (hxy : x ≠ y) :=
    (he.jets (x,y) hxy).1.differentiableAt (by simp)
  refine ⟨hc,hr,he.continuous.measurable,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro x y hxy
    apply hf.away (x,y)
    right
    change R < ‖y-x‖
    rwa [norm_sub_rev]
  · intro x y
    rw [norm_sub_rev]
    exact he.size (x,y)
  · exact fun x y hxy => (left_deriv (hd x y hxy)).differentiableAt
  · exact fun x y hxy => (left_bound (hd x y hxy)).trans (he.jets (x,y) hxy).2.1
  · exact fun x y => he.size (y,x)
  · exact fun x y hxy => (right_deriv (hd y x hxy.symm)).differentiableAt
  · exact fun x y hxy => (right_bound (hd y x hxy.symm)).trans (he.jets (y,x) hxy.symm).2.1
  intro x y hxy
  have h := he.jets (x,y) hxy
  rw [norm_sub_rev]
  exact ⟨(cross_deriv h.1).differentiableAt,(cross_bound h.1).trans h.2.2⟩

theorem profile_regular (B : ℝ) (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F, Profile B R F → Regular C R (Function.curry (kernel F)) := by
  obtain ⟨C,hc,he⟩ := profile_estimates B R
  exact ⟨C,hc,fun F hf => (he F hf).regular hc hf hr⟩

#print axioms Estimates.continuous
#print axioms Estimates.regular
#print axioms profile_regular
end Helmholtz.P1S5Polar
end
