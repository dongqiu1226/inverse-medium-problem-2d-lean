import ScPrincipalBounds

/-!
Lemma 4.2, equation (823). Convert the axial second
derivative bound to the actual pointwise Taylor estimate,
using a real segment between arbitrary x and y.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {u w : Plane → ℝ} {B F h C : ℝ}

theorem component_le (p : Plane) (i : Coord) : |component p i| ≤ ‖p‖ := by
  simpa only [component,unit_axis,mul_one] using abs_real_inner_le_norm p (axis i)

theorem axial_direction_decomp (u : Plane → ℝ) (x d : Plane)
    (hb : ∀ i, |firstAlong u i x| ≤ B) (hp : 0 ≤ B) :
    |fderiv ℝ u x d| ≤ 2*B*‖d‖ := by
  rw [← slope_pair,Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  exact (add_le_add (mul_le_mul (hb 0) (component_le d 0) (abs_nonneg _) hp)
    (mul_le_mul (hb 1) (component_le d 1) (abs_nonneg _) hp)).trans_eq (by ring)

theorem axial_variation (ha : Axial u B F) (hb : 0 < B) (hf : 1 ≤ F)
    (i : Coord) (x y : Plane) :
    |coefficientSlope u y i - coefficientSlope u x i| ≤ 2*(B*F)*‖x-y‖ := by
  obtain ⟨t,_,ht⟩ := taylor_segment
    ((axial_step ha.smooth i).differentiable (by simp)) x (y-x)
  rw [show x+(y-x)=y by abel] at ht
  change |firstAlong u i y - firstAlong u i x| ≤ _
  rw [ht, norm_sub_rev x y]
  exact axial_direction_decomp _ _ _ (fun j ↦ ha.second i j _)
    (mul_nonneg hb.le (zero_le_one.trans hf))

theorem axial_taylor (ha : Axial u B F) (hb : 0 < B) (hf : 1 ≤ F)
    (x y : Plane) : |taylorValue u x y| ≤ 4*(B*F)*‖x-y‖^2 := by
  obtain ⟨t,ht,he⟩ := taylor_segment (ha.smooth.differentiable (by simp)) x (y-x)
  rw [show x+(y-x)=y by abel] at he
  let z := x+t • (y-x)
  have hz : ‖x-z‖ ≤ ‖x-y‖ := by
    rw [norm_sub_rev x z,norm_sub_rev x y]
    unfold z
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have ht' : 0 < F := zero_lt_one.trans_le hf
  have hd (i : Coord) :
      |(coefficientSlope u z i - coefficientSlope u x i)*component (x-y) i| ≤
      2*(B*F)*‖x-y‖*‖x-y‖ := by
    rw [abs_mul]
    exact mul_le_mul ((axial_variation ha hb hf i x z).trans
      (mul_le_mul_of_nonneg_left hz (by positivity))) (component_le _ _) (abs_nonneg _)
        (by positivity)
  have he' : u x-u y = fderiv ℝ u z (x-y) := by
    rw [← neg_sub y x,map_neg]
    rw [← neg_sub (u y) (u x)]
    exact congrArg Neg.neg he
  unfold taylorValue
  rw [he',← slope_pair,← slope_pair,← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [Fin.sum_univ_two]
  exact ((abs_add_le _ _).trans (add_le_add (hd 0) (hd 1))).trans_eq (by ring)

structure DivergenceBounds (u w : Plane → ℝ) (h C : ℝ) : Prop where
  value : ∀ x, |u x| ≤ C*roughLoss h
  slope : ∀ x i, |coefficientSlope u x i| ≤ C*roughLoss h
  potential : ∀ x y, |w x-w y| ≤ C*roughLoss h
  variation : ∀ x y i, |coefficientSlope u y i - coefficientSlope u x i| ≤
    C*roughLoss h*‖x-y‖
  remainder : ∀ x y, |taylorValue u x y| ≤ C*roughLoss h*‖x-y‖^2

theorem divergence_bounds (hh : 0 < h) (hu : h ≤ 1)
    (hb : 0 < B) (ha : Axial u B (roughLoss h))
    (hw : ∀ x, |w x| ≤ B*roughLoss h) :
    DivergenceBounds u w h (4*B) := by
  have hf := rough_lower hh hu
  have hm : 0 ≤ B*roughLoss h := mul_nonneg hb.le (zero_le_one.trans hf)
  have h₁ : B ≤ 4*B*roughLoss h := by nlinarith
  refine ⟨fun x ↦ (ha.val x).trans h₁,fun x i ↦ (ha.first i x).trans h₁,?_,?_,?_⟩
  · intro x y
    exact ((abs_sub _ _).trans (add_le_add (hw x) (hw y))).trans (by linarith)
  · intro x y i
    exact (axial_variation ha hb hf i x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  intro x y
  simpa only [mul_assoc] using axial_taylor ha hb hf x y

#print axioms component_le
#print axioms axial_direction_decomp
#print axioms axial_variation
#print axioms axial_taylor
#print axioms divergence_bounds

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
