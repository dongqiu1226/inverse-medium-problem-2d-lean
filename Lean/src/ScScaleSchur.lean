import ScRowDilation
import ScCompactSchur

/-!
Lemma 4.2, equation (823). A two-sided Schur test with
the actual scaled majorant in two dimensions. Both integrals
are taken on the whole plane.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial
open Helmholtz2D.FiniteIteration


def diagonalScale (s : ℝ) (x y : Plane) := s⁻¹ • (x-y)
def diagonalTail (s : ℝ) (x y : Plane) :=
  (s^2)⁻¹*radialTail ‖diagonalScale s x y‖

variable {s D W : ℝ} {K : SpatialKernel} {A : Op}

theorem diag_pos (hs : 0 < s) (x y : Plane) : 0 < diagonalTail s x y := by
  unfold diagonalTail radialTail
  positivity

theorem diag_swap (s : ℝ) (x y : Plane) : diagonalTail s x y = diagonalTail s y x := by
  unfold diagonalTail diagonalScale
  rw [norm_smul,norm_smul,norm_sub_rev]

theorem diag_continuous (hs : 0 < s) (x : Plane) : Continuous (diagonalTail s x) := by
  unfold diagonalTail diagonalScale radialTail
  fun_prop (disch := first | positivity | (intro y; positivity))

theorem diag_mass (hs : 0 < s) (hu : s ≤ 1)
    (ht : ∀ x : Plane, Integrable (fun y ↦ radialTail (dist x y)) ∧
      (∫ y, radialTail (dist x y)) ≤ W)
    (x : Plane) : Integrable (diagonalTail s x) ∧ (∫ y, diagonalTail s x y) ≤ W := by
  have hd (y : Plane) : diagonalTail s x y ≤ (s^2)⁻¹*radialTail (dist x y) := by
    have he : dist x y ≤ ‖diagonalScale s x y‖ := by
      rw [diagonalScale,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
        dist_eq_norm_sub]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ hs |>.mpr hu)
    unfold diagonalTail radialTail
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by gcongr) 3)) (by positivity)
  refine ⟨((ht x).1.const_mul ((s^2)⁻¹)).mono_nonneg
    (diag_continuous hs x).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ (diag_pos hs x y).le) (Eventually.of_forall hd),?_⟩
  unfold diagonalTail diagonalScale
  rw [integral_const_mul,row_dilation hs x (fun z ↦ radialTail ‖z‖),
    inv_mul_cancel_left₀ (by positivity)]
  simpa only [dist_zero_left] using (ht 0).2

theorem diag_schur (hs : 0 < s) (hu : s ≤ 1)
    (hw : 0 < W)
    (ht : ∀ x : Plane, Integrable (fun y ↦ radialTail (dist x y)) ∧
      (∫ y, radialTail (dist x y)) ≤ W)
    (hd : 0 < D) (ha : kernelAction A K)
    (hm : Measurable (Function.uncurry K))
    (hb : ∀ x y, ‖K x y‖ ≤ D*diagonalTail s x y) :
    ‖A‖ ≤ D*W := by
  have h (x : Plane) (f : Plane → ℂ) (hf : Measurable f)
      (he : ∀ y, ‖f y‖ ≤ D*diagonalTail s x y) :
      Integrable (fun y ↦ ‖f y‖) ∧ (∫ y, ‖f y‖) ≤ D*W := by
    obtain ⟨hi,h₁⟩ := diag_mass hs hu ht x
    have hj := (hi.const_mul D).mono_nonneg hf.norm.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall he)
    refine ⟨hj,(integral_mono hj (hi.const_mul D) he).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h₁ hd.le
  have hrow (x : Plane) := h x (K x) (hm.comp (measurable_const.prodMk measurable_id)) (hb x)
  have hcol (y : Plane) := h y (fun x ↦ K x y) (hm.comp (measurable_id.prodMk measurable_const))
    (fun x ↦ (hb x y).trans_eq (by rw [diag_swap s x y]))
  have hp : 0 < D*W := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hp.le
  intro f
  have he := schur K f (A f) hp hp.le hm
    (Eventually.of_forall hrow) (Eventually.of_forall hcol) (ha f)
  rw [← sq,Real.sqrt_sq hp.le] at he
  exact he

#print axioms diag_pos
#print axioms diag_swap
#print axioms diag_continuous
#print axioms diag_mass
#print axioms diag_schur

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
