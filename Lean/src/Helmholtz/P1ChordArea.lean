import Mathlib

/-!
Class C, Lemma 5.9, source/main.tex lines 3171–3182 and 3221–3231.
Estimate both charts of the excluded inner lines in Lebesgue outer measure.
The support in slope coordinates need only have finite area. The inverse
chart has uniformly small Lipschitz norm on the restricted impact region.
-/
noncomputable section
namespace Helmholtz.P1ChordArea
open MeasureTheory Set Real
open scoped NNReal ENNReal

abbrev Pair := ℝ × ℝ

def width (u : ℝ) := Real.sqrt (1 + u ^ 2)

theorem width_one (u : ℝ) : 1 ≤ width u :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg u))

theorem width_dist (u v : ℝ) : |width u - width v| ≤ |u-v| := by
  have aux (x : ℝ) : |x| ≤ width x := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < width u + width v by
    linarith [width_one u, width_one v])
  have h : |u+v| ≤ width u + width v := (abs_add_le _ _).trans (add_le_add (aux u) (aux v))
  calc
    _ = |(width u - width v)*(width u + width v)| := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ width u + width v by
        linarith [width_one u, width_one v])]
    _ = |(u-v)*(u+v)| := by
      congr 1
      rw [mul_comm (width u - width v), ← sq_sub_sq, width, width, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
      ring
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem arctan_dist (u v : ℝ) : |arctan u - arctan v| ≤ |u-v| := by
  have h : LipschitzWith 1 Real.arctan := by
    refine lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan ?_
    intro x
    change ‖deriv Real.arctan x‖ ≤ (1 : ℝ)
    rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by linarith [sq_nonneg x]) |>.trans (by norm_num)
  simpa [Real.dist_eq] using h.dist_le_mul u v

def chart (h : ℝ) (s : Pair) : Pair :=
  (arctan (h*s.1), h*s.2 / width (h*s.1))

def admissible (h : ℝ) (F : Set Pair) : Set Pair :=
  {s ∈ F | |(chart h s).2| ≤ 1/5}

theorem chart_lip {h : ℝ} (hh : 0 < h) (F : Set Pair) :
    LipschitzOnWith ⟨2*h, by positivity⟩ (chart h) (admissible h F) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x _ y hy
  have d₁ : |h*x.1-h*y.1| ≤ h*dist x y := by
    rw [← mul_sub, abs_mul, abs_of_pos hh, Prod.dist_eq, Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hh.le
  have d₂ : |h*x.2-h*y.2| ≤ h*dist x y := by
    rw [← mul_sub, abs_mul, abs_of_pos hh, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hh.le
  have hx (z : Pair) : (chart h z).2 * width (h*z.1) = h*z.2 :=
    div_mul_cancel₀ _ (by linarith [width_one (h*z.1)])
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  change max _ _ ≤ 2*h*dist x y
  apply max_le
  · exact (arctan_dist _ _).trans (by linarith [abs_nonneg (h*x.1-h*y.1)])
  · have haux : |(chart h y).2| ≤ 1 := hy.2.trans (by norm_num)
    calc
      _ ≤ |(chart h x).2 - (chart h y).2| * width (h*x.1) :=
        le_mul_of_one_le_right (abs_nonneg _) (width_one _)
      _ = |(h*x.2-h*y.2) + (chart h y).2 * (width (h*y.1) - width (h*x.1))| := by
        conv_lhs =>
          rhs
          rw [← abs_of_nonneg (show 0 ≤ width (h*x.1) by linarith [width_one (h*x.1)])]
        rw [← abs_mul]
        congr 1
        linear_combination hx x - hx y
      _ ≤ |h*x.2-h*y.2| + |(chart h y).2| * |width (h*y.1) - width (h*x.1)| := by
        rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ _ := by
        have e := mul_le_of_le_one_left (abs_nonneg (width (h*y.1) - width (h*x.1))) haux
        rw [abs_sub_comm (width (h*y.1))] at e ⊢
        linarith [width_dist (h*x.1) (h*y.1)]

theorem image_area {s : Set Pair} {f : Pair → Pair} {L : ℝ≥0}
    (hf : LipschitzOnWith L f s) :
    volume (f '' s) ≤ ENNReal.ofReal ((L:ℝ)^2) * volume s := by
  have b := hf.hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [hausdorffMeasure_prod_real, show (2:ℝ) = ↑(2:ℕ) by norm_num,
    ENNReal.rpow_natCast, ENNReal.coe_nnreal_eq,
    ← ENNReal.ofReal_pow (by positivity)] at b
  exact b

def bad (h : ℝ) (F : Set Pair) : Set Pair :=
  {z | -(π/2) < z.1 ∧ z.1 < π/2 ∧ |z.2| ≤ 1/5 ∧
    (tan z.1 / h, z.2 / (h * cos z.1)) ∈ F}

theorem bad_area {h : ℝ} (hh : 0 < h) (F : Set Pair) :
    volume (bad h F) ≤ ENNReal.ofReal (4*h^2) * volume F := by
  have sub : bad h F ⊆ chart h '' admissible h F := by
    rintro ⟨θ,p⟩ ⟨hθ,hθ',hp,hF⟩
    let x : Pair := (tan θ / h, p / (h*cos θ))
    have inv : chart h x = (θ,p) := by
      have hw : 1 / width (tan θ) = cos θ :=
        (Real.cos_arctan _).symm.trans (congrArg Real.cos (Real.arctan_tan hθ hθ'))
      have hc := Real.cos_pos_of_mem_Ioo (show θ ∈ Ioo (-(π/2)) (π/2) from ⟨hθ,hθ'⟩)
      simp only [chart,x, mul_div_cancel₀ _ hh.ne', Real.arctan_tan hθ hθ']
      refine Prod.ext ?_ ?_
      · rfl
      change h * (p / (h * cos θ)) / width (tan θ) = p
      rw [div_eq_mul_one_div, hw]
      field_simp
    exact ⟨x, ⟨hF, by rw [inv]; exact hp⟩, inv⟩
  refine (measure_mono sub).trans ((image_area (chart_lip hh F)).trans ?_)
  change ENNReal.ofReal ((2*h)^2) * _ ≤ _
  rw [show (2*h)^2 = 4*h^2 by ring]
  exact mul_le_mul_of_nonneg_left (measure_mono (fun _ hs => hs.1)) (by positivity)

/-- Reverse orientation of a chord on the angular cover. -/
def reverseLine (z : Pair) : Pair := (z.1 + π,-z.2)

theorem reverse_lip : LipschitzWith 1 reverseLine := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp [reverseLine,Prod.dist_eq, Real.dist_eq]

def vertical : Set Pair := {-(π/2),π/2,3*π/2} ×ˢ (univ : Set ℝ)

theorem vertical_null : volume vertical = 0 := by
  rw [vertical, Measure.volume_eq_prod, Measure.prod_prod,
    (show volume ({-(π/2),π/2,3*π/2} : Set ℝ) = 0 from
      (by simp : ({-(π/2),π/2,3*π/2} : Set ℝ).Finite).measure_zero _),zero_mul]

def excluded (h : ℝ) (F : Set Pair) :=
  (bad h F ∪ reverseLine '' bad h F) ∪ vertical

theorem two_chart_area {h : ℝ} (hh : 0 < h) (F : Set Pair) :
    volume (excluded h F) ≤ ENNReal.ofReal (8*h^2) * volume F := by
  unfold excluded
  refine (measure_union_le _ _).trans ?_
  rw [vertical_null, add_zero]
  have hr : volume (reverseLine '' bad h F) ≤ volume (bad h F) := by
    simpa using image_area (reverse_lip.lipschitzOnWith (s := bad h F))
  refine (measure_union_le _ _).trans ((add_le_add (bad_area hh F) (hr.trans (bad_area hh F))).trans ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    show 4*h^2+4*h^2=8*h^2 by ring]

/-- Apply the chart estimate to the actual support from the line transform,
using the canonical volume-preserving identification of the two planes. -/
def coordinates (z : Pair) : EuclideanSpace ℝ (Fin 2) := !₂[z.1,z.2]

theorem coordinate_measure (F : Set (EuclideanSpace ℝ (Fin 2))) (hF : MeasurableSet F) :
    volume (coordinates ⁻¹' F) = volume F := by
  have hm := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  exact hm.measure_preimage hF.nullMeasurableSet

/-- Distortion on each observed sheet, in local angular coordinates.
A bounded derivative of the extension map has to be supplied geometrically.
The bound applies to restrictions of the bad set, including nonmeasurable ones. -/
theorem extended_area {h : ℝ} (hh : 0 < h)
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hF : MeasurableSet F) {D : Set Pair}
    {f : Pair → Pair} {L : ℝ≥0} (hf : LipschitzOnWith L f D) :
    volume (f '' (D ∩ excluded h (coordinates ⁻¹' F))) ≤
      ENNReal.ofReal (8*(L:ℝ)^2*h^2) * volume F := by
  have hm := two_chart_area hh (coordinates ⁻¹' F)
  rw [coordinate_measure F hF] at hm
  refine (image_area (hf.mono inter_subset_left)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((measure_mono inter_subset_right).trans hm)
    (show 0 ≤ ENNReal.ofReal ((L:ℝ)^2) by positivity)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    show (L:ℝ)^2 * (8*h^2) = 8*(L:ℝ)^2*h^2 by ring]

#print axioms coordinate_measure
#print axioms extended_area
#print axioms reverse_lip
#print axioms vertical_null
#print axioms two_chart_area
#print axioms width_one
#print axioms width_dist
#print axioms arctan_dist
#print axioms chart_lip
#print axioms image_area
#print axioms bad_area
end Helmholtz.P1ChordArea
end
