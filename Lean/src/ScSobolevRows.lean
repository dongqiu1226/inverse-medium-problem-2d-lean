import ScColumnInterpolation
import ScSmoothFamily

/-!
Lemma 4.7, lines 1126–1134. The weight comes from the
actual L² smoothing estimate with ρ=39/40. No pointwise C¹,¹
bound on the perturbation is used in this branch.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def orderedInteraction (rev : Bool) (r s : RowFamily) (v : Signal) :=
  if rev then interaction s r v else interaction r s v

def sobolevCost (K B C Q : ℝ) :=
  (2*Real.pi)⁻¹ * (Real.sqrt 2*C) * (K*B*C*Q)

variable {h k K B C Q S : ℝ} {e : ℕ → CircleL2}
variable {v q : Signal} {r s Δ : RowFamily}

theorem defect_power (hh : 0 < h) :
    (radius h)^(5/2:ℝ) = h^(39/16:ℝ) := by
  unfold radius
  rw [← Real.rpow_mul hh.le]
  norm_num

theorem sobolev_mass (he : circleBasis e) (hh : 0 < h) (hk : 0 < k)
    (hb : h*k ≤ B) (hK : 0 ≤ K) (hc : 0 ≤ C)
    (hr : AEStronglyMeasurable r volume) (hrow : ∀ᵐ x ∂(volume : Measure Plane), ‖r x‖ ≤ C)
    (hΔ : boundedRow Δ) (ht : columnTransfer (multiplyRow q r) Δ (K*k))
    (hq : ‖q‖ ≤ Q*(radius h)^(5/2:ℝ)) :
    (∫ x, ‖Δ x‖^2) ≤ (K*B*C*Q*h^(23/16:ℝ))^2 := by
  have hq' := hq
  rw [defect_power hh] at hq'
  have hB := (mul_pos hh hk).trans_le hb
  have hQ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hq')
    (by positivity : 0 < h^(39/16:ℝ))
  refine (weighted_transfer he hr hc hrow hΔ ht).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ K*(B/h)*(C*(Q*h^(39/16:ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hh).mpr (by rw [mul_comm]; exact hb)) hK)
        (mul_le_mul_of_nonneg_left hq' hc) (by positivity) (by positivity)
    _ = _ := by
      rw [show (39/16:ℝ) = 1+23/16 by norm_num,Real.rpow_add hh,Real.rpow_one]
      field_simp [hh.ne'] <;> ring

theorem ordered_hs (he : circleBasis e) (ha : 0 ≤ K) (hb : 0 ≤ B)
    (hr : boundedRow r) (hs : boundedRow (multiplyRow v s))
    (hc : ColumnBound (multiplyRow v s) K)
    (h1 : (∫ x, ‖r x‖^2) ≤ B^2) (rev : Bool) :
    ‖orderedInteraction rev r s v‖ ≤ (2*Real.pi)⁻¹*(K*B) := by
  cases rev
  · exact estimate_left_row he ha hb hr hs hc h1
  · exact estimate_right_row he ha hb hs hr hc h1

theorem ordered_column (he : circleBasis e) (ha : 0 ≤ K) (hb : 0 ≤ B)
    (hr : boundedRow r) (hs : boundedRow (multiplyRow v s))
    (hc : ColumnBound r K)
    (h2 : (∫ x, ‖multiplyRow v s x‖^2) ≤ B^2) (rev : Bool) :
    ‖orderedInteraction rev r s v‖ ≤ (2*Real.pi)⁻¹*(K*B) := by
  cases rev
  · exact column_left he ha hb hr hs hc h2
  · exact column_right he ha hb hs hr hc h2

theorem sobolev_replacement (he : circleBasis e)
    (hh : 0 < h) (hu : h ≤ 1) (hk : 0 < k) (hb : h*k ≤ B)
    (hK : 0 ≤ K) (hc : 0 ≤ C) (hQ : 0 ≤ Q)
    (hr : AEStronglyMeasurable r volume)
    (hrow : ∀ᵐ x ∂(volume : Measure Plane), ‖r x‖ ≤ C)
    (hs : AEStronglyMeasurable s volume)
    (hrow' : ∀ᵐ x ∂(volume : Measure Plane), ‖s x‖ ≤ C)
    (hcol : ColumnBound s (C*h^(1/2:ℝ))) (hv : budget83 v S)
    (hΔ : boundedRow Δ) (ht : columnTransfer (multiplyRow q r) Δ (K*k))
    (hq : ‖q‖ ≤ Q*(radius h)^(5/2:ℝ)) (rev : Bool) :
    ‖orderedInteraction rev Δ s v‖ ≤ sobolevCost K B C Q*h^(3/2:ℝ)*S := by
  have hB := (mul_pos hh hk).trans_le hb
  have hS := (norm_nonneg _).trans hv.1
  have hm := sobolev_mass he hh hk hb hK hc hr hrow hΔ ht hq
  have hcol' := tested_column hh hc hs hrow' hcol hv
  refine (ordered_hs he (by positivity : 0 ≤ Real.sqrt 2*C*S*h^(1/8:ℝ))
    (by positivity : 0 ≤ K*B*C*Q*h^(23/16:ℝ)) hΔ
    (multiply_size hs hc hrow' v).1 hcol' hm rev).trans ?_
  calc
    _ = sobolevCost K B C Q*h^(25/16:ℝ)*S := by
      unfold sobolevCost
      rw [show (25/16:ℝ) = 1/8+23/16 by norm_num,Real.rpow_add hh]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh hu (by norm_num))
      (by unfold sobolevCost; positivity)) hS

#print axioms defect_power
#print axioms sobolev_mass
#print axioms ordered_hs
#print axioms ordered_column
#print axioms sobolev_replacement

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
