import ScComparisonOrder

/-!
Lemma 4.7, lines 1142–1157. High v against the full
difference and low v against the comparison error. Only
the low-low term with J remains to be projected.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


variable {r s d : RowFamily} {v z : Signal}
variable {h C S : ℝ} {e : ℕ → CircleL2}

theorem angular_rep (rev : Bool) (r s : RowFamily) (v : Signal) :
    orderedInteraction rev r s v =
      ((2*Real.pi:ℝ):ℂ)⁻¹ • angularContraction rev r (multiplyRow v s) := by
  cases rev
  · exact put_weight_right r s v
  · exact put_weight_left s r v

theorem weight_acceptable (hs : rowControl s C) (v : Signal) :
    boundedRow (multiplyRow v s) :=
  (multiply_size hs.1.1 ((norm_nonneg _).trans (hs.2 0))
    (Eventually.of_forall hs.2) v).1

theorem subtract_weight (hr : boundedRow r) (hs : rowControl s C)
    (v z : Signal) (rev : Bool) :
    orderedInteraction rev r s (v-z) =
      orderedInteraction rev r s v - orderedInteraction rev r s z := by
  simp only [angular_rep,angularContraction]
  rw [← smul_sub,← integral_sub
    (contraction_integrable hr (weight_acceptable hs v) rev)
    (contraction_integrable hr (weight_acceptable hs z) rev)]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v z] with x hx
  simp only [multiplyRow,hx,Pi.sub_apply,ordered_smul]
  rw [sub_smul]

theorem subtract_row (hr : boundedRow r) (hd : boundedRow d) (hs : rowControl s C)
    (v : Signal) (rev : Bool) :
    orderedInteraction rev (r-d) s v =
      orderedInteraction rev r s v - orderedInteraction rev d s v := by
  simp only [angular_rep,angularContraction]
  rw [← smul_sub,← integral_sub
    (contraction_integrable hr (weight_acceptable hs v) rev)
    (contraction_integrable hd (weight_acceptable hs v) rev)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [Pi.sub_apply,change_slot rev,change_slot rev,change_slot rev]
  change tensorMap (!rev) (multiplyRow v s x) (r x - d x) =
    tensorMap (!rev) (multiplyRow v s x) (r x) -
    tensorMap (!rev) (multiplyRow v s x) (d x)
  exact map_sub _ _ _

theorem interaction_split (hr : boundedRow r) (hd : boundedRow d) (hs : rowControl s C)
    (v z : Signal) (rev : Bool) :
    orderedInteraction rev r s v - orderedInteraction rev d s z =
      orderedInteraction rev r s (v-z) + orderedInteraction rev (r-d) s z := by
  rw [subtract_weight hr hs,subtract_row hr hd hs]
  abel


def smoothCost (C : ℝ) := (2*Real.pi)⁻¹*(C^3 + 3*C^5)

theorem split_estimate (he : circleBasis e) (hh : 0 < h) (hu : h ≤ 1)
    (hc : 0 ≤ C) (hS : 0 ≤ S) (hr : boundedRow r) (hd : boundedRow d)
    (hs : rowControl s C)
    (hΔ : ColumnBound r (C*h^(23/16:ℝ)))
    (hE : ColumnBound (r-d) (3*C^3*h^(3/2:ℝ)))
    (hv : ‖v-z‖ ≤ C*h^(1/4:ℝ)*S) (hz : ‖z‖ ≤ C*S) (rev : Bool) :
    ‖orderedInteraction rev r s v - orderedInteraction rev d s z‖ ≤
      smoothCost C*h^(3/2:ℝ)*S := by
  rw [interaction_split hr hd hs]
  have h₁ := controlled_column he (by positivity : 0 ≤ C*h^(23/16:ℝ))
    hc hr hs hΔ (v-z) rev
  have h₂ := controlled_column he (by positivity : 0 ≤ 3*C^3*h^(3/2:ℝ))
    hc (row_sub hr hd) hs hE z rev
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  calc
    _ ≤ (2*Real.pi)⁻¹ * (C*h^(23/16:ℝ)*(C*(C*h^(1/4:ℝ)*S))) +
          (2*Real.pi)⁻¹ * (3*C^3*h^(3/2:ℝ)*(C*(C*S))) := by
      gcongr
    _ = (2*Real.pi)⁻¹*C^3*h^(27/16:ℝ)*S +
          (2*Real.pi)⁻¹*(3*C^5)*h^(3/2:ℝ)*S := by
      rw [show (27/16:ℝ) = 23/16+1/4 by norm_num,Real.rpow_add hh]
      ring
    _ ≤ (2*Real.pi)⁻¹*C^3*h^(3/2:ℝ)*S +
          (2*Real.pi)⁻¹*(3*C^5)*h^(3/2:ℝ)*S :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hh hu (by norm_num)) (by positivity)) hS) le_rfl
    _ = _ := by unfold smoothCost; ring

#print axioms angular_rep
#print axioms weight_acceptable
#print axioms subtract_weight
#print axioms subtract_row
#print axioms interaction_split
#print axioms split_estimate

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
