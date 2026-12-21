import ScDiskMatches

/-!
Lemma 4.7, lines 1137–1157. A single C may majorize
the old bounds after taking the maximum. The low factor
J below includes E and both inverse square roots.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


variable {h C B D : ℝ} {P J Q Q₀ : Op} {X Y : Synthesis}

theorem three_scales (hh : 0 < h) (hu : h ≤ 1) (hc : 0 ≤ C)
    {a b c : ℝ} (he : 3/2 ≤ a+(b+c)) :
    C*h^a*(C*h^b*(C*h^c)) ≤ C^3*h^(3/2:ℝ) := by
  calc
    _ = C^3*h^(a+(b+c)) := by rw [Real.rpow_add hh,Real.rpow_add hh]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh hu he) (by positivity)

theorem lifted_scale (hh : 0 < h) (hu : h ≤ 1) (hc : 0 ≤ C)
    (hq : ‖Q‖ ≤ C*(radius h)^2) :
    ‖Q‖ ≤ C*h^(31/16:ℝ) := by
  refine hq.trans (mul_le_mul_of_nonneg_left ?_ hc)
  have he : (radius h)^2 = h^((39/40:ℝ)*((2:ℕ):ℝ)) := by
    unfold radius
    rw [Real.rpow_mul hh.le,Real.rpow_natCast]
  rw [he]
  exact Real.rpow_le_rpow_of_exponent_ge hh hu (by norm_num)

theorem low_scales (hh : 0 < h) (hu : h ≤ 1) (hc : 0 ≤ C)
    (hp : ‖P‖ ≤ C*h^(-1:ℝ)) (hJ : ‖P-J‖ ≤ C)
    (hq : ‖Q‖ ≤ C*(radius h)^2) (h₀ : ‖Q₀‖ ≤ C*h^(31/16:ℝ))
    (he : ‖Q-Q₀‖ ≤ C*h^2) (hx : ‖X-Y‖ ≤ C*h^(23/16:ℝ))
    (hy : ‖Y‖ ≤ C*h^(1/2:ℝ)) :
    ‖compareLow P J Q Q₀ X Y‖ ≤ 3*C^3*h^(3/2:ℝ) := by
  have hE : ‖Q-Q₀‖ ≤ C*h^(2:ℝ) := by simpa using he
  have hj : ‖P-J‖ ≤ C*h^(0:ℝ) := by simpa using hJ
  refine (compare_low_bound hp hj (lifted_scale hh hu hc hq) h₀ hE hx hy).trans ?_
  refine (add_le_add (add_le_add
    (three_scales hh hu hc (a := -1) (b := 31/16) (c := 23/16) (by norm_num))
    (three_scales hh hu hc (a := -1) (b := 2) (c := 1/2) (by norm_num)))
    (three_scales hh hu hc (a := 0) (b := 31/16) (c := 1/2) (by norm_num))).trans_eq ?_
  ring

theorem low_column {s r d : RowFamily} {L : ℝ}
    (hh : 0 < h) (hu : h ≤ 1) (hc : 0 ≤ C)
    (hp : ‖P‖ ≤ C*h^(-1:ℝ)) (hJ : ‖P-J‖ ≤ C)
    (hq : ‖Q‖ ≤ C*(radius h)^2) (h₀ : ‖Q₀‖ ≤ C*h^(31/16:ℝ))
    (he : ‖Q-Q₀‖ ≤ C*h^2)
    (hx : Represents X (diskRow L r)) (hy : Represents Y (diskRow L s))
    (hs : boundedRow (diskRow L s)) (hr : boundedRow (diskRow L r))
    (hv : ColumnBound (diskRow L s) (C*h^(1/2:ℝ)))
    (hΔ : ColumnBound (diskRow L s-diskRow L r) (C*h^(23/16:ℝ)))
    (hd : boundedRow d) (hz : ∀ x, L < ‖x‖ → d x = 0)
    (hid : rowMatches L (diskRow L s-diskRow L r) (P.comp (Q.comp X)))
    (hlow : rowMatches L d (J.comp (Q₀.comp Y))) :
    ColumnBound (diskRow L s-diskRow L r-d) (3*C^3*h^(3/2:ℝ)) := by
  have hv' := represented_bound hy (by positivity : 0 ≤ C*h^(1/2:ℝ)) hv
  have hΔ' := represented_bound (represented_difference hy hx)
    (by positivity : 0 ≤ C*h^(23/16:ℝ)) hΔ
  rw [norm_sub_rev] at hΔ'
  refine matches_bound (matches_difference hid hlow) (row_sub (row_sub hs hr) hd) ?_
    (low_scales hh hu hc hp hJ hq h₀ he hΔ' hv')
  intro x h
  simp [diskRow,not_le.mpr h,hz x h]

#print axioms three_scales
#print axioms lifted_scale
#print axioms low_scales
#print axioms low_column

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
