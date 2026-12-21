import ScReciprocal

/-!
Lemma 4.2, line 828. For b=1/√m use u=b² and
w=b·Δb. The estimate on w is needed only as a zeroth
order bound.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {b m : Plane → ℝ} {B C F : ℝ}

theorem square_first (hb : ContDiff ℝ ∞ b) (i : Coord) (x : Plane) :
    firstAlong (fun z ↦ b z*b z) i x = 2*b x*firstAlong b i x := by
  rw [first_product hb hb]
  ring

theorem square_second (hb : ContDiff ℝ ∞ b) (i j : Coord) (x : Plane) :
    secondAlong (fun z ↦ b z*b z) i j x =
      2*firstAlong b j x*firstAlong b i x + 2*b x*secondAlong b i j x := by
  have hd := ((axis_has_deriv hb x j).const_mul 2).mul (axis_has_deriv (axial_step hb i) x j)
  have he := axis_has_deriv (axial_step (hb.mul hb) i) x j
  change HasDerivAt (fun t : ℝ ↦ firstAlong (fun z ↦ b z*b z) i (x+t • axis j))
    (secondAlong (fun z ↦ b z*b z) i j x) 0 at he
  rw [show firstAlong (fun z ↦ b z*b z) i = fun z ↦ 2*b z*firstAlong b i z from
    funext (square_first hb i)] at he
  simpa only [zero_smul,add_zero,secondAlong] using he.unique hd

theorem square_axial (hb : Axial b B F) (hB : 0 < B) (hF : 1 ≤ F) :
    Axial (fun z ↦ b z*b z) (4*B^2) F := by
  have hf : 0 < F := zero_lt_one.trans_le hF
  refine ⟨hb.smooth.mul hb.smooth,?_,?_,?_⟩
  · intro x
    rw [abs_mul]
    exact (mul_le_mul (hb.val x) (hb.val x) (abs_nonneg _) hB.le).trans (by nlinarith)
  · intro i x
    rw [square_first hb.smooth,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2*B*B := by gcongr; exact hb.val x; exact hb.first i x
      _ ≤ _ := by nlinarith
  intro i j x
  rw [square_second hb.smooth]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*B*B + 2*B*(B*F) := by
      gcongr
      · exact hb.first j x
      · exact hb.first i x
      · exact hb.val x
      exact hb.second i j x
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hF)]

theorem potential_control (hb : Axial (rootReciprocal m) B F)
    (hp : 0 < B) (hf : 1 ≤ F) (x : Plane) :
    |conjugatePotential m x| ≤ 4*B^2*F := by
  have hp' := zero_lt_one.trans_le hf
  rw [conjugatePotential,abs_mul,Fin.sum_univ_two]
  have ht := (abs_add_le _ _).trans (add_le_add (hb.second 0 0 x) (hb.second 1 1 x))
  refine (mul_le_mul (hb.val x) ht (abs_nonneg _) hp.le).trans ?_
  nlinarith [mul_nonneg (sq_nonneg B) hp'.le]

theorem principal_control (hm : Axial m C F) (hp : ∀ x, 0 < m x)
    (hb : 0 < B) (hc : 0 < C) (hf : 1 ≤ F)
    (hi : ∀ x, (m x)⁻¹ ≤ B^2) :
    let D := 4*rootSize B C^2
    Axial (principalCoeff m) D F ∧ ∀ x, |conjugatePotential m x| ≤ D*F := by
  have h := reciprocal_bounds hm hp hb hc hf hi
  have h' : 0 < rootSize B C := by unfold rootSize; positivity
  refine ⟨?_,potential_control h h' hf⟩
  rw [reciprocal_square hp]
  exact square_axial h h' hf

#print axioms square_first
#print axioms square_second
#print axioms square_axial
#print axioms potential_control
#print axioms principal_control

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
