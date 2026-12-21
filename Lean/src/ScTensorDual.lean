import ScEnergyChange

/-!
Lemma 4.7, lines 1120 and 1126–1135. Tensor contraction
in each of the two angular slots. The transpose in the
measured pairing is bilinear, so conjugation occurs in
the Riesz representation, not in the measured product.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def orderedTensor (rev : Bool) (r s : CircleL2) :=
  if rev then tensorVector s r else tensorVector r s

theorem ordered_inner (rev : Bool) (r s u v : CircleL2) :
    inner ℂ (orderedTensor rev r s) (orderedTensor rev u v) =
      inner ℂ r u * inner ℂ s v := by
  cases rev <;> simp [orderedTensor,tensor_inner,mul_comm]

theorem ordered_norm (rev : Bool) (r s : CircleL2) :
    ‖orderedTensor rev r s‖ = ‖r‖*‖s‖ := by
  cases rev <;> simp [orderedTensor,tensor_norm,mul_comm]

theorem change_slot (rev : Bool) (r s : CircleL2) :
    orderedTensor rev r s = orderedTensor (!rev) s r := by
  cases rev <;> rfl

theorem ordered_add (rev : Bool) (r s t : CircleL2) :
    orderedTensor rev r (s+t) = orderedTensor rev r s + orderedTensor rev r t := by
  have h (x y : CircleL2) :
      inner ℂ (orderedTensor rev x y) (orderedTensor rev r (s+t) -
        (orderedTensor rev r s + orderedTensor rev r t)) = 0 := by
    simp only [inner_sub_right,inner_add_right,ordered_inner]
    ring
  apply sub_eq_zero.mp
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  rw [inner_sub_left,inner_add_left,h,h,h]
  simp

theorem ordered_smul (rev : Bool) (r s : CircleL2) (a : ℂ) :
    orderedTensor rev r (a • s) = a • orderedTensor rev r s := by
  have h (x y : CircleL2) :
      inner ℂ (orderedTensor rev x y) (orderedTensor rev r (a • s) -
        a • orderedTensor rev r s) = 0 := by
    simp only [inner_sub_right,inner_smul_right,ordered_inner]
    ring
  apply sub_eq_zero.mp
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  rw [inner_sub_left,inner_smul_left,h,h]
  simp

def tensorMap (rev : Bool) (r : CircleL2) : CircleL2 →L[ℂ] TwoAngles :=
  let L : CircleL2 →ₗ[ℂ] TwoAngles := {
    toFun := orderedTensor rev r
    map_add' := ordered_add rev r
    map_smul' := fun a s ↦ ordered_smul rev r s a }
  L.mkContinuous ‖r‖ (fun s ↦ (ordered_norm rev r s).le)

/-- Riesz contraction on the last argument. -/
def tensorDual (rev : Bool) (z : TwoAngles) (r : CircleL2) : CircleL2 :=
  adjoint (tensorMap rev r) z

theorem tensor_duality (rev : Bool) (z : TwoAngles) (r s : CircleL2) :
    inner ℂ (tensorDual rev z r) s = inner ℂ z (orderedTensor rev r s) :=
  adjoint_inner_left _ _ _

theorem tensor_dual_bound (rev : Bool) (z : TwoAngles) (r : CircleL2) :
    ‖tensorDual rev z r‖ ≤ ‖z‖*‖r‖ := by
  let u := tensorDual rev z r
  have h := norm_inner_le_norm (𝕜 := ℂ) z (orderedTensor rev r u)
  rw [← tensor_duality,ordered_norm,← mul_assoc] at h
  change ‖inner ℂ u u‖ ≤ ‖z‖*‖r‖*‖u‖ at h
  have hu : ‖inner ℂ u u‖ = ‖u‖^2 := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hu,sq] at h
  rcases (norm_nonneg u).eq_or_lt with he | hp
  · change ‖u‖ ≤ _
    rw [← he]
    positivity
  exact le_of_mul_le_mul_right h hp

theorem tensor_dual_difference (rev : Bool) (z : TwoAngles) (r s : CircleL2) :
    tensorDual rev z (r-s) = tensorDual rev z r - tensorDual rev z s := by
  have he (u : CircleL2) : inner ℂ (tensorDual rev z (r-s) -
      (tensorDual rev z r - tensorDual rev z s)) u = 0 := by
    have hq (v : CircleL2) : orderedTensor rev v u = tensorMap (!rev) u v :=
      change_slot rev v u
    rw [inner_sub_left,inner_sub_left,tensor_duality,tensor_duality,tensor_duality,
      hq,hq,hq,map_sub,inner_sub_right,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (he _))

theorem tensor_dual_continuous (rev : Bool) (z : TwoAngles) :
    Continuous (tensorDual rev z) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hp : 0 < ‖z‖+1 := by positivity
  refine ⟨ε/(‖z‖+1),by positivity,?_⟩
  intro s hs
  rw [dist_eq_norm,← tensor_dual_difference]
  rw [dist_eq_norm] at hs
  refine (tensor_dual_bound _ _ _).trans_lt ?_
  linarith only [(lt_div_iff₀ hp).mp hs,norm_nonneg (s-r)]

#print axioms ordered_inner
#print axioms ordered_norm
#print axioms change_slot
#print axioms ordered_add
#print axioms ordered_smul
#print axioms tensor_duality
#print axioms tensor_dual_bound
#print axioms tensor_dual_difference
#print axioms tensor_dual_continuous

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
