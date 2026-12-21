import ScContraction

/-!
Lemma 4.7, lines 1120–1135 and 1139–1147. A spatial
weight can be put on either factor. The estimates are on
two angular variables with the dσ normalization.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def multiplyRow (v : Signal) (r : RowFamily) : RowFamily :=
  fun x ↦ v x • r x

variable {r s : RowFamily} {v : Signal} {C A B : ℝ} {e : ℕ → CircleL2}

theorem multiply_measurable (hr : AEStronglyMeasurable r volume) (v : Signal) :
    AEStronglyMeasurable (multiplyRow v r) volume :=
  (Lp.memLp v).aestronglyMeasurable.smul hr

theorem multiply_size (hr : AEStronglyMeasurable r volume) (hc : 0 ≤ C)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), ‖r x‖ ≤ C) (v : Signal) :
    boundedRow (multiplyRow v r) ∧
    (∫ x, ‖multiplyRow v r x‖^2) ≤ (C*‖v‖)^2 := by
  have hm := multiply_measurable hr v
  have hi := (Lp.memLp v).norm.integrable_sq.const_mul (C^2)
  have hs : (fun x ↦ ‖multiplyRow v r x‖^2) ≤ᵐ[volume] fun x ↦ C^2*‖v x‖^2 := by
    filter_upwards [hu] with x hx
    rw [multiplyRow,norm_smul,mul_comm ‖v x‖,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) 2
  have hg : Integrable (fun x ↦ ‖multiplyRow v r x‖^2) :=
    hi.mono_nonneg (hm.norm.pow 2) (Eventually.of_forall fun _ ↦ sq_nonneg _) hs
  refine ⟨⟨hm,hg⟩,(integral_mono_ae hg hi hs).trans_eq ?_⟩
  rw [integral_const_mul,← signal_energy,mul_pow]

theorem weighted_tensor (rev : Bool) (a : ℂ) (u w : CircleL2) :
    orderedTensor rev (a • u) w = a • orderedTensor rev u w := by
  rw [change_slot rev,ordered_smul,change_slot (!rev)]
  simp

theorem put_weight_left (r s : RowFamily) (v : Signal) :
    interaction r s v =
      ((2*Real.pi:ℝ):ℂ)⁻¹ • angularContraction false (multiplyRow v r) s := by
  unfold interaction angularContraction
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [multiplyRow,weighted_tensor]
  rw [angularPair,smul_comm]
  rfl

theorem put_weight_right (r s : RowFamily) (v : Signal) :
    interaction r s v =
      ((2*Real.pi:ℝ):ℂ)⁻¹ • angularContraction true (multiplyRow v s) r := by
  unfold interaction angularContraction
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [multiplyRow,weighted_tensor]
  rw [angularPair,smul_comm]
  rfl

theorem estimate_right_row (he : circleBasis e) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : boundedRow (multiplyRow v r)) (hs : boundedRow s)
    (hc : ColumnBound (multiplyRow v r) A)
    (h2 : (∫ x, ‖s x‖^2) ≤ B^2) :
    ‖interaction r s v‖ ≤ (2*Real.pi)⁻¹*(A*B) := by
  rw [put_weight_left,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (contraction_bound he ha hb hr hs hc h2 false)
    (by positivity)

theorem estimate_left_row (he : circleBasis e) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : boundedRow r) (hs : boundedRow (multiplyRow v s))
    (hc : ColumnBound (multiplyRow v s) A)
    (h1 : (∫ x, ‖r x‖^2) ≤ B^2) :
    ‖interaction r s v‖ ≤ (2*Real.pi)⁻¹*(A*B) := by
  rw [put_weight_right,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (contraction_bound he ha hb hs hr hc h1 true)
    (by positivity)

theorem column_left (he : circleBasis e) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : boundedRow r) (hs : boundedRow (multiplyRow v s)) (hc : ColumnBound r A)
    (h2 : (∫ x, ‖multiplyRow v s x‖^2) ≤ B^2) :
    ‖interaction r s v‖ ≤ (2*Real.pi)⁻¹*(A*B) := by
  have h : interaction r s v =
      ((2*Real.pi:ℝ):ℂ)⁻¹ • angularContraction false r (multiplyRow v s) :=
    put_weight_right r s v
  rw [h,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (contraction_bound he ha hb hr hs hc h2 false)
    (by positivity)

theorem column_right (he : circleBasis e) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : boundedRow (multiplyRow v r)) (hs : boundedRow s) (hc : ColumnBound s A)
    (h1 : (∫ x, ‖multiplyRow v r x‖^2) ≤ B^2) :
    ‖interaction r s v‖ ≤ (2*Real.pi)⁻¹*(A*B) := by
  have h : interaction r s v =
      ((2*Real.pi:ℝ):ℂ)⁻¹ • angularContraction true s (multiplyRow v r) :=
    put_weight_left r s v
  rw [h,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (contraction_bound he ha hb hs hr hc h1 true)
    (by positivity)

#print axioms multiply_measurable
#print axioms multiply_size
#print axioms weighted_tensor
#print axioms put_weight_left
#print axioms put_weight_right
#print axioms estimate_right_row
#print axioms estimate_left_row
#print axioms column_left
#print axioms column_right

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
