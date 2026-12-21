import Helmholtz.P1S5OffDiagonal

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
Pass from derivatives of the joint kernel on the product space to
the two restrictions and the operator-valued mixed derivative used
by the finite-difference argument.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Helmholtz.Data Helmholtz.P1S5Kernel Filter
open scoped Topology
set_option maxHeartbeats 1400000

abbrev Joint := Plane × Plane
abbrev InL := ContinuousLinearMap.inl ℝ Plane Plane
abbrev InR := ContinuousLinearMap.inr ℝ Plane Plane

def restrictRight : (Joint →L[ℝ] ℝ) →L[ℝ] Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ Plane Joint ℝ).flip InR

theorem restrict_norm : ‖restrictRight‖ ≤ 1 := by
  refine restrictRight.opNorm_le_bound zero_le_one ?_
  intro f
  change ‖f.comp InR‖ ≤ _
  rw [one_mul]
  exact (f.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Plane Plane))

variable {A : Joint → ℝ} {x y : Plane}

theorem left_deriv (ha : DifferentiableAt ℝ A (x,y)) :
    HasFDerivAt (fun z => A (z,y)) ((fderiv ℝ A (x,y)).comp InL) x :=
  ha.hasFDerivAt.comp x (f:=fun z => (z,y)) (hasFDerivAt_prodMk_left _ _)

theorem right_deriv (ha : DifferentiableAt ℝ A (x,y)) :
    HasFDerivAt (fun z => A (x,z)) ((fderiv ℝ A (x,y)).comp InR) y :=
  ha.hasFDerivAt.comp y (f:=fun z => (x,z)) (hasFDerivAt_prodMk_right _ _)

theorem left_bound (ha : DifferentiableAt ℝ A (x,y)) :
    ‖fderiv ℝ (fun z => A (z,y)) x‖ ≤ ‖fderiv ℝ A (x,y)‖ := by
  rw [(left_deriv ha).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Plane Plane))

theorem right_bound (ha : DifferentiableAt ℝ A (x,y)) :
    ‖fderiv ℝ (fun z => A (x,z)) y‖ ≤ ‖fderiv ℝ A (x,y)‖ := by
  rw [(right_deriv ha).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Plane Plane))

theorem cross_deriv (ha : ContDiffAt ℝ 2 A (x,y)) :
    HasFDerivAt (fun z => fderiv ℝ (fun w => A (z,w)) y)
      (restrictRight.comp ((fderiv ℝ (fderiv ℝ A) (x,y)).comp InL)) x := by
  have ht : ContDiffAt ℝ 1 (fderiv ℝ A) (x,y) := ha.fderiv_right (by norm_num)
  have hd := (ht.differentiableAt (by simp)).hasFDerivAt.comp x
    (f:=fun z => (z,y)) (hasFDerivAt_prodMk_left _ _)
  apply (restrictRight.hasFDerivAt.comp x hd).congr_of_eventuallyEq
  have hc : ContinuousAt (fun z => (z,y)) x := by fun_prop
  filter_upwards [hc.eventually (ha.eventually (by simp))] with z hz
  exact (right_deriv (hz.differentiableAt (by simp))).fderiv

theorem cross_bound (ha : ContDiffAt ℝ 2 A (x,y)) :
    ‖fderiv ℝ (fun z => fderiv ℝ (fun w => A (z,w)) y) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ A) (x,y)‖ := by
  rw [(cross_deriv ha).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) restrict_norm).trans ?_)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Plane Plane))

#print axioms restrict_norm
#print axioms left_deriv
#print axioms right_deriv
#print axioms left_bound
#print axioms right_bound
#print axioms cross_deriv
#print axioms cross_bound
end Helmholtz.P1S5Polar
end
