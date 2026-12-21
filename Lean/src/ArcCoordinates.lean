import VerticalChords

/- Lemma 5.9, flat boundary change of variables. Class C.
Arc lengths are lifted to ℝ before reducing them modulo 2πR. The sign
of the horizontal displacement distinguishes the two orientations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart

def xcoord (R t : ℝ) := R * Real.cos (t/R)
def ycoord (R t : ℝ) := R * Real.sin (t/R)
def rightArc (R : ℝ) (s : Plane) := arcPlus R (s 0) (s 1)
def leftArc (R : ℝ) (s : Plane) := arcMinus R (s 0) (s 1)
def secant (R u v : ℝ) := (ycoord R u-ycoord R v)/(xcoord R u-xcoord R v)
def chordLine (R : ℝ) (uv : ℝ × ℝ) : Plane :=
  !₂[secant R uv.1 uv.2, ycoord R uv.1 - secant R uv.1 uv.2 * xcoord R uv.1]
def meets (R : ℝ) (s : Plane) (u : ℝ) : Prop :=
  ycoord R u = s 1 + s 0 * xcoord R u

theorem circle_eq (R u : ℝ) : (xcoord R u)^2 + (ycoord R u)^2 = R^2 := by
  unfold xcoord ycoord
  rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]

theorem secant_meets (R : ℝ) (uv : ℝ × ℝ) (hne : xcoord R uv.1 ≠ xcoord R uv.2) :
    meets R (chordLine R uv) uv.1 ∧ meets R (chordLine R uv) uv.2 := by
  have h : secant R uv.1 uv.2 * (xcoord R uv.1 - xcoord R uv.2) =
      ycoord R uv.1 - ycoord R uv.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  constructor
  · change ycoord R uv.1 = ycoord R uv.1 - secant R uv.1 uv.2 * xcoord R uv.1 +
      secant R uv.1 uv.2 * xcoord R uv.1
    ring
  · change ycoord R uv.2 = ycoord R uv.1 - secant R uv.1 uv.2 * xcoord R uv.1 +
      secant R uv.1 uv.2 * xcoord R uv.2
    linarith

theorem unique_secant {R u v : ℝ} {s : Plane}
    (hu : meets R s u) (hv : meets R s v) (hne : xcoord R u ≠ xcoord R v) :
    chordLine R (u,v) = s := by
  have h : secant R u v = s 0 := by
    apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
    unfold meets at hu hv
    rw [hu,hv]
    ring
  ext i
  fin_cases i
  · exact h
  · change ycoord R u - secant R u v * xcoord R u = s 1
    unfold meets at hu
    rw [h,hu]
    ring

theorem arc_constraints {R : ℝ} (hR : 0 < R) {s : Plane} (hs : |lineDistance s| < R) :
    meets R s (rightArc R s) ∧ meets R s (leftArc R s) ∧
    xcoord R (leftArc R s) < xcoord R (rightArc R s) := by
  let θ := Real.arctan (s 0)
  let α := tilt R (s 0) (s 1)
  let D := Real.sqrt (1+(s 0)^2)
  have hd : 0 < D := zero_lt_one.trans_le (slope_length _).1
  have hst : Real.sin θ = s 0 / D := by
    simpa [θ,D,one_div] using Real.sin_arctan (s 0)
  have hct : Real.cos θ = 1/D := by
    simpa [θ,D,one_div] using Real.cos_arctan (s 0)
  have hsa : Real.sin α = (s 1 / D) / R := by
    have h := abs_lt.mp (normalized_lt hR hs)
    exact Real.sin_arcsin h.1.le h.2.le
  have hca : 0 < Real.cos α := by
    have h : |(s 1/D)/R| < 1 := normalized_lt hR hs
    have hp : 0 < 1-((s 1/D)/R)^2 := by
      have hh := pow_lt_pow_left₀ h (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
      rw [sq_abs,one_pow] at hh
      exact sub_pos.mpr hh
    change 0 < Real.cos (Real.arcsin ((s 1/D)/R))
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.mpr hp
  have hu : rightArc R s / R = θ + α := mul_div_cancel_left₀ _ hR.ne'
  have hv : leftArc R s / R = θ + Real.pi - α := mul_div_cancel_left₀ _ hR.ne'
  have htr : Real.sin θ = s 0 * Real.cos θ := by rw [hst,hct]; ring
  have hsum : Real.cos θ + s 0 * Real.sin θ = D := by
    have hq : D^2 = 1+(s 0)^2 := Real.sq_sqrt (by positivity)
    rw [hct,hst,← mul_div_assoc,← add_div,← sq,← hq,sq,mul_div_cancel_right₀ _ hd.ne']
  have hmain : R * (Real.cos θ + s 0 * Real.sin θ) * Real.sin α = s 1 := by
    rw [hsum,hsa]
    have hn := hR.ne'
    have hdn := hd.ne'
    field_simp
  refine ⟨?_,?_,?_⟩
  · unfold meets ycoord xcoord
    rw [hu,Real.sin_add,Real.cos_add]
    linarith only [hmain,congrArg (fun x => R*x*Real.cos α) htr]
  · unfold meets ycoord xcoord
    rw [hv,Real.sin_sub,Real.cos_sub,Real.sin_add_pi,Real.cos_add_pi]
    linarith only [hmain,congrArg (fun x => R*x*Real.cos α) htr]
  · unfold xcoord
    rw [hu,hv,Real.cos_add,Real.cos_sub,Real.sin_add_pi,Real.cos_add_pi,hct]
    exact mul_lt_mul_of_pos_left
      (by linarith [mul_pos (one_div_pos.mpr hd) hca]) hR

theorem intersection_pair {R : ℝ} {s : Plane} {u v : ℝ}
    (hu : meets R s u) (hv : meets R s v) (hne : xcoord R u ≠ xcoord R v) :
    (1+(s 0)^2) * (xcoord R u+xcoord R v) + 2*s 0*s 1 = 0 := by
  have hu' := circle_eq R u
  have hv' := circle_eq R v
  unfold meets at hu hv
  rw [hu] at hu'
  rw [hv] at hv'
  apply (mul_eq_zero.mp (show (xcoord R u-xcoord R v) *
    ((1+(s 0)^2) * (xcoord R u+xcoord R v)+2*s 0*s 1) = 0 by
      linarith only [hu',hv'])).resolve_left (sub_ne_zero.mpr hne)

theorem only_two {R : ℝ} (hR : 0 < R) {s : Plane} (hs : |lineDistance s| < R)
    {u : ℝ} (hu : meets R s u) :
    xcoord R u = xcoord R (rightArc R s) ∨ xcoord R u = xcoord R (leftArc R s) := by
  obtain ⟨ha,hb,hlt⟩ := arc_constraints hR hs
  by_contra! h
  have h₁ := intersection_pair hu ha h.1
  have h₂ := intersection_pair hu hb h.2
  have hd := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 1+(s 0)^2)
  linarith

theorem right_range {R : ℝ} (hR : 0 < R) (s : Plane) :
    rightArc R s / R ∈ Ioo (-Real.pi) Real.pi := by
  have hl := Real.neg_pi_div_two_lt_arctan (s 0)
  have hu := Real.arctan_lt_pi_div_two (s 0)
  have ha := Real.neg_pi_div_two_le_arcsin (lineDistance s / R)
  have hb := Real.arcsin_le_pi_div_two (lineDistance s / R)
  change R * (Real.arctan (s 0) + Real.arcsin (lineDistance s/R)) / R ∈ _
  rw [mul_div_cancel_left₀ _ hR.ne']
  constructor <;> linarith

theorem left_range {R : ℝ} (hR : 0 < R) (s : Plane) :
    leftArc R s / R ∈ Ioo 0 (2*Real.pi) := by
  have hl := Real.neg_pi_div_two_lt_arctan (s 0)
  have hu := Real.arctan_lt_pi_div_two (s 0)
  have ha := Real.neg_pi_div_two_le_arcsin (lineDistance s / R)
  have hb := Real.arcsin_le_pi_div_two (lineDistance s / R)
  change R * (Real.arctan (s 0)+Real.pi - Real.arcsin (lineDistance s/R)) / R ∈ _
  rw [mul_div_cancel_left₀ _ hR.ne']
  constructor <;> linarith

/-- Every arc length in the canonical interval is represented by the
lifted position or its translate by one period. Endpoints of the
canonical interval are included. -/
theorem lift_alternatives {R u v : ℝ} (hR : 0 < R)
    (hu : u/R ∈ Icc 0 (2*Real.pi)) (hv : v/R ∈ Ioo (-Real.pi) (2*Real.pi))
    (hx : xcoord R u = xcoord R v) (hy : ycoord R u = ycoord R v) :
    u = v ∨ u = v + (2*Real.pi)*R := by
  have h₁ : Real.cos (u/R) = Real.cos (v/R) := mul_left_cancel₀ hR.ne' hx
  have h₂ : Real.sin (u/R) = Real.sin (v/R) := mul_left_cancel₀ hR.ne' hy
  have he : Complex.exp ((((u/R:ℝ):ℂ)*Complex.I)-(((v/R:ℝ):ℂ)*Complex.I)) = 1 := by
    rw [Complex.exp_sub,div_eq_iff (Complex.exp_ne_zero _),one_mul,
      Complex.exp_mul_I,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_cos,
      ← Complex.ofReal_sin,← Complex.ofReal_sin,h₁,h₂]
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
  have hi := congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at hi
  have eq : u/R - v/R = (k:ℝ)*(2*Real.pi) := by linarith only [hi]
  have hp := Real.pi_pos
  have hl : (-1:ℝ) < k := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*Real.pi)
    linarith [hu.1,hv.2]
  have hh : (k:ℝ) < 2 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*Real.pi)
    linarith [hu.2,hv.1]
  have hk₀ : -1 < k := by exact_mod_cast hl
  have hk₁ : k < 2 := by exact_mod_cast hh
  have hraw : u-v = (k:ℝ)*(2*Real.pi)*R :=
    (div_eq_iff hR.ne').mp (by rw [sub_div]; exact eq)
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · left
    norm_num at hraw
    linarith
  · right
    norm_num at hraw
    linarith

theorem endpoint_choices {R u : ℝ} {s : Plane} (hR : 0 < R)
    (hs : |lineDistance s| < R) (hu : u/R ∈ Icc 0 (2*Real.pi)) (hm : meets R s u) :
    (u = rightArc R s ∨ u = rightArc R s + (2*Real.pi)*R) ∨ u = leftArc R s := by
  obtain ⟨ha,hb,_⟩ := arc_constraints hR hs
  rcases only_two hR hs hm with hx | hx
  · have hr := right_range hR s
    left
    apply lift_alternatives hR hu ⟨hr.1,by linarith [hr.2,Real.pi_pos]⟩ hx
    unfold meets at hm ha
    rw [hm,ha,hx]
  · have hl := left_range hR s
    have hy : ycoord R u = ycoord R (leftArc R s) := by
      unfold meets at hm hb
      rw [hm,hb,hx]
    right
    rcases lift_alternatives hR hu ⟨by linarith [hl.1,Real.pi_pos],hl.2⟩ hx hy with h | h
    · exact h
    · have hu' := (div_le_iff₀ hR).mp hu.2
      have hv' := (lt_div_iff₀ hR).mp hl.1
      linarith

theorem lift_x (R u : ℝ) (hR : 0 < R) :
    xcoord R (u + 2*Real.pi*R) = xcoord R u := by
  unfold xcoord
  rw [add_div,mul_div_cancel_right₀ _ hR.ne',Real.cos_add_two_pi]

theorem lifted_injective {R : ℝ} (hR : 0 < R) {S : Set Plane}
    (hs : ∀ s ∈ S, |lineDistance s| < R) :
    InjOn (fun s => (rightArc R s,leftArc R s)) S := by
  have hinv (s : Plane) (ht : s ∈ S) :
      chordLine R (rightArc R s,leftArc R s) = s := by
    obtain ⟨ha,hb,hc⟩ := arc_constraints hR (hs s ht)
    exact unique_secant ha hb (ne_of_gt hc)
  intro s h t k e
  exact (hinv s h).symm.trans ((congrArg (chordLine R) e).trans (hinv t k))

#print axioms circle_eq
#print axioms secant_meets
#print axioms unique_secant
#print axioms arc_constraints
#print axioms intersection_pair
#print axioms only_two
#print axioms right_range
#print axioms left_range
#print axioms lift_alternatives
#print axioms endpoint_choices
#print axioms lift_x
#print axioms lifted_injective
end Helmholtz.Concentration.Lines.Endpoint
end
