import ScLemma47Sobolev

/-!
Lemma 4.7, line 1135. The simultaneous change of factors
is estimated before taking the band norm. The exponents
are those of Lemma 4.5 with μ=7/16.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


variable {h A B C D L : ℝ} {u v : Total} {s r t w : RowFamily}

theorem difference_bound (hh : 0 < h)
    (hs : ∀ x, ‖x‖ ≤ L → anglesOf v s x)
    (hr : ∀ x, ‖x‖ ≤ L → anglesOf u r x)
    (hs' : boundedRow (diskRow L s)) (hr' : boundedRow (diskRow L r))
    (hb : ∀ g, scaledH2 L h (differenceWave u v g) (B*h^(23/16:ℝ)*‖g‖)) :
    ColumnBound (diskRow L s-diskRow L r) (2*Real.pi*B*h^(23/16:ℝ)) := by
  intro g
  obtain ⟨f,Y,Z,hf,_,_,_,hz⟩ := hb g
  have hf' : ‖f‖ ≤ B*h^(23/16:ℝ)*‖g‖ := by
    refine le_trans ?_ hz
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  have hd := row_sub hs' hr'
  refine ⟨column_integrable hd g,(disk_difference hs hr hd hf).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hf' 2) (sq_nonneg _)).trans_eq ?_
  ring

theorem difference_row (hh : 0 < h) (hb : 0 ≤ B)
    (hs : ∀ x, ‖x‖ ≤ L → anglesOf v s x)
    (hr : ∀ x, ‖x‖ ≤ L → anglesOf u r x)
    (hs' : boundedRow (diskRow L s)) (hr' : boundedRow (diskRow L r))
    (hdiff : ∀ x, ‖x‖ ≤ L → ∀ g : CircleL2,
      ‖synthesisValue v g x-synthesisValue u g x‖ ≤ B*h^(7/16:ℝ)*‖g‖) :
    rowControl (diskRow L s-diskRow L r) (2*Real.pi*B*h^(7/16:ℝ)) := by
  refine ⟨row_sub hs' hr',fun x ↦ ?_⟩
  rw [Pi.sub_apply]
  by_cases hx : ‖x‖ ≤ L
  · rw [disk_eval hx,disk_eval hx,mul_assoc]
    exact row_dual_difference (hs x hx) (hr x hx) (by positivity) (hdiff x hx)
  rw [disk_zero hx,disk_zero hx,sub_zero,norm_zero]
  positivity

theorem controlled_column {e : ℕ → CircleL2}
    (he : circleBasis e) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hr : boundedRow r) (hs : rowControl s C) (hcol : ColumnBound r A)
    (v : Signal) (rev : Bool) :
    ‖orderedInteraction rev r s v‖ ≤ (2*Real.pi)⁻¹ * (A*(C*‖v‖)) := by
  have h := multiply_size hs.1.1 hc (Eventually.of_forall hs.2) v
  exact ordered_column he ha (by positivity) hr h.1 hcol h.2 rev

theorem double_change {e : ℕ → CircleL2} (he : circleBasis e)
    (hh : 0 < h) (hu : h ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : boundedRow r) (hs : boundedRow s)
    (hcol : ColumnBound (s-r) (A*h^(23/16:ℝ)))
    (hrow : rowControl (t-w) (B*h^(7/16:ℝ))) (v : Signal) :
    ‖interaction (s-r) (t-w) v‖ ≤
      ((2*Real.pi)⁻¹*A*B)*h^(3/2:ℝ)*‖v‖ := by
  have hc := controlled_column he (show 0 ≤ A*h^(23/16:ℝ) by positivity)
    (show 0 ≤ B*h^(7/16:ℝ) by positivity) (row_sub hs hr) hrow hcol v false
  apply hc.trans
  calc
    _ = ((2*Real.pi)⁻¹*A*B)*h^(30/16:ℝ)*‖v‖ := by
      rw [show (30/16:ℝ) = 23/16 + 7/16 by norm_num,Real.rpow_add hh]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh hu (by norm_num)) (by positivity))
      (norm_nonneg _)

#print axioms difference_bound
#print axioms difference_row
#print axioms controlled_column
#print axioms double_change

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
