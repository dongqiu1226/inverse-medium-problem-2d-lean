import ArcMeasure

/- Lemma 5.9. Convert a vanishing affine line integral to a vanishing
integral along the actual endpoint segment, in either orientation.
The pullback uses a signed displacement and its absolute Jacobian. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart

def circlePoint (R t : ℝ) : Plane := !₂[xcoord R t,ycoord R t]

theorem circlePoint_norm {R : ℝ} (hR : 0 < R) (u : ℝ) : ‖circlePoint R u‖ = R := by
  have h : ‖circlePoint R u‖^2 = R^2 := by
    rw [plane_norm_square]
    exact circle_eq R u
  nlinarith [norm_nonneg (circlePoint R u)]

theorem chord_quadratic {R u v : ℝ} {s : Plane}
    (hu : meets R s u) (hv : meets R s v) (hne : xcoord R u ≠ xcoord R v)
    (x : ℝ) :
    x^2 + (s 1 + s 0*x)^2 - R^2 =
      (1+(s 0)^2)*(x - xcoord R u)*(x - xcoord R v) := by
  have h := intersection_pair hu hv hne
  have hq := circle_eq R u
  unfold meets at hu
  rw [hu] at hq
  linear_combination hq + (x - xcoord R u)*h

theorem parameter_iff {R u v : ℝ} {s : Plane}
    (hu : meets R s u) (hv : meets R s v) (hne : xcoord R u ≠ xcoord R v)
    (t : ℝ) :
    (xcoord R v - xcoord R u) * t + xcoord R u ∈ chordDomain R s ↔
      t ∈ Icc (0:ℝ) 1 := by
  let b := xcoord R v - xcoord R u
  let x := b*t + xcoord R u
  have hb : b ≠ 0 := sub_ne_zero.mpr hne.symm
  have he : x^2 + (s 1 + s 0*x)^2 - R^2 =
      ((1+(s 0)^2)*b^2) * (t*(t-1)) := by
    rw [chord_quadratic hu hv hne]
    unfold x b
    ring
  have hp : 0 < (1+(s 0)^2)*b^2 := by positivity
  change x^2 + (s 1 + s 0*x)^2 ≤ R^2 ↔ 0 ≤ t ∧ t ≤ 1
  have hsign := mul_le_mul_iff_right₀ hp (b := t*(t-1)) (c := 0)
  rw [mul_zero] at hsign
  rw [← sub_nonpos, he, hsign]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg t,sq_nonneg (t-1)]
  · exact fun h => mul_nonpos_of_nonneg_of_nonpos h.1 (sub_nonpos.mpr h.2)

theorem segment_param {R u v : ℝ} {s : Plane}
    (hu : meets R s u) (hv : meets R s v) (t : ℝ) :
    let x := (xcoord R v - xcoord R u)*t + xcoord R u
    (!₂[x,s 1+s 0*x] : Plane) = chord (circlePoint R u) (circlePoint R v) t := by
  unfold meets at hu hv
  ext i
  fin_cases i <;> simp [chord,circlePoint,hu,hv] <;> ring

theorem segment_jacobian {R u v : ℝ} {s : Plane}
    (hu : meets R s u) (hv : meets R s v) :
    ‖circlePoint R v - circlePoint R u‖ =
      |xcoord R v-xcoord R u| * Real.sqrt (1+(s 0)^2) := by
  have h : ‖circlePoint R v - circlePoint R u‖^2 =
      (|xcoord R v-xcoord R u| * Real.sqrt (1+(s 0)^2))^2 := by
    rw [plane_norm_square,mul_pow,sq_abs,Real.sq_sqrt (by positivity)]
    unfold meets at hu hv
    simp [circlePoint,hu,hv]
    <;> ring
  nlinarith [norm_nonneg (circlePoint R v-circlePoint R u),
    mul_nonneg (abs_nonneg (xcoord R v-xcoord R u)) (Real.sqrt_nonneg (1+(s 0)^2))]

theorem affine_integral (F : ℝ → ℝ) {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    (∫ y, F y) = |b| * ∫ t : ℝ, F (b*t+x) := by
  let G := fun t => F (t+x)
  have h : (∫ t, G t) = ∫ y, F y := integral_add_right_eq_self F x
  change _ = |b| * ∫ t : ℝ, G (b*t)
  rw [Measure.integral_comp_mul_left G b,h,abs_inv,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr hb),one_mul]

theorem arcChord_as_segment {R u v : ℝ} {s : Plane} (hu : meets R s u) (hv : meets R s v)
    (hne : xcoord R u ≠ xcoord R v) (f : Plane → ℝ) :
    arcChord f R s = ‖circlePoint R v-circlePoint R u‖ *
      ∫ t in (0:ℝ)..1, f (chord (circlePoint R u) (circlePoint R v) t) := by
  let b := xcoord R v - xcoord R u
  let L := Real.sqrt (1+(s 0)^2)
  let F := fun x : ℝ => L * f !₂[x,s 1 + s 0*x]
  let G := fun t : ℝ => f (chord (circlePoint R u) (circlePoint R v) t)
  have hb : b ≠ 0 := sub_ne_zero.mpr hne.symm
  have hm : MeasurableSet (chordDomain R s) :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have he : (fun t : ℝ => (chordDomain R s).indicator F (b*t+xcoord R u)) =
      fun t => L * (Icc (0:ℝ) 1).indicator G t := by
    funext t
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem ((parameter_iff hu hv hne t).mpr ht),indicator_of_mem ht]
      unfold F G
      rw [segment_param hu hv t]
    · rw [indicator_of_notMem (mt (parameter_iff hu hv hne t).mp ht),
        indicator_of_notMem ht,mul_zero]
  change (∫ x in chordDomain R s, F x) =
    ‖circlePoint R v-circlePoint R u‖ * ∫ t in (0:ℝ)..1, G t
  rw [← integral_indicator hm,affine_integral _ hb (xcoord R u),he,
    integral_const_mul,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one,← mul_assoc,segment_jacobian hu hv]
  <;> rfl

theorem zero_segment {R u v : ℝ} {s : Plane} (hu : meets R s u) (hv : meets R s v)
    (hne : xcoord R u ≠ xcoord R v) {f : Plane → ℝ} (hz : arcChord f R s = 0) :
    (∫ t in (0:ℝ)..1, f (chord (circlePoint R u) (circlePoint R v) t)) = 0 := by
  rw [arcChord_as_segment hu hv hne f] at hz
  have h : circlePoint R v ≠ circlePoint R u :=
    fun h => hne (congrArg (fun z : Plane => z 0) h.symm)
  exact (mul_eq_zero.mp hz).resolve_left (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))

#print axioms circlePoint_norm
#print axioms chord_quadratic
#print axioms parameter_iff
#print axioms segment_param
#print axioms segment_jacobian
#print axioms affine_integral
#print axioms arcChord_as_segment
#print axioms zero_segment
end Helmholtz.Concentration.Lines.Endpoint
end
