import CoChordGeometry
import Helmholtz.P1ChordGeometry

/-!
Class C. Lemma 5.9, source/main.tex 3221–3225.
Use the actual angle coordinates in Data.arcPair. The two
semicircles avoid a seam in each inverse endpoint map. The scalar
estimates are adapted from OuArcDistance.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Set Metric Filter MeasureTheory
open Helmholtz.Concentration.Lines Helmholtz.Concentration.Lines.Endpoint
open Helmholtz.Concentration.MetricPair Helmholtz.P1ChordArea
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1450000

theorem circle_difference {R : ℝ} (hr : 0 < R) (u v : ℝ) :
    ‖circlePoint R u-circlePoint R v‖ =
      2*R*|Real.sin ((u/R-v/R)/2)| := by
  have he : ‖circlePoint R u-circlePoint R v‖^2 =
      (2*R*|Real.sin ((u/R-v/R)/2)|)^2 := by
    rw [plane_norm_square,mul_pow,sq_abs,Real.sin_sq_eq_half_sub,
      show 2*((u/R-v/R)/2) = u/R-v/R by ring,Real.cos_sub]
    simp only [PiLp.sub_apply]
    change (R * Real.cos (u/R)-R * Real.cos (v/R))^2 +
      (R * Real.sin (u/R)-R * Real.sin (v/R))^2 = _
    linear_combination R^2 * Real.sin_sq_add_cos_sq (u/R) +
      R^2 * Real.sin_sq_add_cos_sq (v/R)
  have hp : 0 ≤ 2*R*|Real.sin ((u/R-v/R)/2)| := by positivity
  nlinarith [norm_nonneg (circlePoint R u-circlePoint R v)]

theorem arc_distance {R : ℝ} (hr : 0 < R) (u v : ℝ) :
    ‖circlePoint R u-circlePoint R v‖ ≤ |u-v| := by
  rw [circle_difference hr]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity : 0 ≤ 2*R)).trans_eq ?_
  rw [← sub_div,abs_div,abs_div,abs_of_pos hr,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  field_simp

theorem arc_inverse {R u v : ℝ} (hr : 0 < R) (h : |u/R-v/R| ≤ Real.pi) :
    |u-v| ≤ (Real.pi/2)*‖circlePoint R u-circlePoint R v‖ := by
  have hl : |(u/R-v/R)/2| ≤ Real.pi/2 := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hπ := Real.pi_pos
  rw [circle_difference hr]
  calc
    |u-v| = (Real.pi/2)*(2*R*(2/Real.pi*|(u/R-v/R)/2|)) := by
      rw [← sub_div,abs_div,abs_div,abs_of_pos hr,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hl) (by positivity))
      (by positivity)

def halfChart (i : Bool) (R : ℝ) (s : ℝ) : Prop :=
  if i then s/R ∈ Icc 0 Real.pi else s/R ∈ Icc Real.pi (2*Real.pi)

theorem half_exists {R s : ℝ} (hs : s/R ∈ Icc 0 (2*Real.pi)) :
    ∃ i, halfChart i R s := by
  rcases le_total (s/R) Real.pi with hl | hr
  · exact ⟨true,show s/R ∈ Icc 0 Real.pi from ⟨hs.1,hl⟩⟩
  exact ⟨false,show s/R ∈ Icc Real.pi (2*Real.pi) from ⟨hr,hs.2⟩⟩

theorem half_inverse {R u v : ℝ} {i : Bool} (hr : 0 < R)
    (hu : halfChart i R u) (hv : halfChart i R v) :
    |u-v| ≤ Real.pi/2 * ‖circlePoint R u-circlePoint R v‖ := by
  apply arc_inverse hr
  cases i <;> simp [halfChart] at hu hv <;> rw [abs_le] <;> constructor <;> linarith


def outerPoint (B θ : ℝ) := circlePoint B (B*θ)

theorem outer_inverse {B : ℝ} (hB : 1 ≤ B) {i : Bool} {s t : ℝ}
    (hs : halfChart i 1 s) (ht : halfChart i 1 t) :
    |s-t| ≤ Real.pi/2 * ‖outerPoint B s-outerPoint B t‖ := by
  have hb : 0 < B := by linarith
  have hs' : halfChart i B (B*s) := by
    simpa only [halfChart,mul_div_cancel_left₀ _ hb.ne',div_one] using hs
  have ht' : halfChart i B (B*t) := by
    simpa only [halfChart,mul_div_cancel_left₀ _ hb.ne',div_one] using ht
  have hh := half_inverse hb hs' ht'
  rw [← mul_sub,abs_mul,abs_of_pos hb] at hh
  exact (le_mul_of_one_le_left (abs_nonneg _) hB).trans hh

abbrev Sheet := Bool × Bool

def belongs (i : Sheet) (x : Pair) := halfChart i.1 1 x.1 ∧ halfChart i.2 1 x.2

def canonicalSet : Set Pair := Helmholtz.Data.angles ×ˢ Helmholtz.Data.angles

theorem has_sheet {x : Pair} (hx : x ∈ canonicalSet) : ∃ i, belongs i x := by
  obtain ⟨i,hi⟩ := half_exists (R:=1) (s:=x.1)
    (by rw [div_one]; exact ⟨hx.1.1,hx.1.2.le⟩)
  obtain ⟨j,hj⟩ := half_exists (R:=1) (s:=x.2)
    (by rw [div_one]; exact ⟨hx.2.1,hx.2.2.le⟩)
  exact ⟨(i,j),hi,hj⟩

#print axioms circle_difference
#print axioms arc_distance
#print axioms arc_inverse
#print axioms half_exists
#print axioms half_inverse
#print axioms outer_inverse
#print axioms has_sheet
end Helmholtz.Concentration.P1S5Geometry
end
