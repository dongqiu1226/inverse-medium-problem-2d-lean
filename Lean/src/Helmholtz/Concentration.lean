import Mathlib

/-!
# Concentration of travel-time differences

The targets below are propositions, with separate proved reductions.
The line numbers are from the paper snapshot with SHA-256 prefix cfca6635.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate Polynomial
namespace Helmholtz.Concentration

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def lineIntegral (q : Plane → ℝ) (s : Plane) : ℝ :=
  ∫ x : ℝ, q !₂[x, s 1 + s 0 * x]

/-- Unitary angular-frequency convention of line 666. -/
def hat (G : Plane → ℂ) (ξ : Plane) : ℂ :=
  ((2*Real.pi : ℝ) : ℂ)⁻¹ * ∫ z : Plane,
    Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * G z

def ConeDecay (G : Plane → ℂ) (c : ℝ) (D : ℕ) : Prop :=
  tsupport (hat G) ⊆ {ξ : Plane | |ξ 0| / c ≤ ξ 1} ∧
  ContDiff ℝ D G ∧ ∃ C : ℝ, 0 < C ∧ ∀ i ≤ D, ∀ z : Plane,
    ‖iteratedFDeriv ℝ i G z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹

def AreaWitness (c : ℝ) (r D : ℕ) (q : Plane → ℝ) (G : Plane → ℂ) : Prop :=
  q ≠ 0 ∧ ContDiff ℝ r q ∧ HasCompactSupport q ∧
    tsupport q ⊆ {z : Plane | |z 0| ≤ c} ∧
    volume (tsupport (lineIntegral q)) < ⊤ ∧
    (∀ s : Plane, lineIntegral q s = (G s).im) ∧ ConeDecay G c D

/-- Open target, Lemma B.1 (2844–2857). The operator norm bound on the
Fréchet derivatives represents the finite collection of partial bounds. -/
def FiniteAreaGoal : Prop :=
  ∀ c : ℝ, 0 < c → c < 1/32 → ∀ r D : ℕ, 6 ≤ r → max 20 (r+8) ≤ D →
    ∃ (q : Plane → ℝ) (G : Plane → ℂ), AreaWitness c r D q G

/-- Lines 2861–2869. The tridiagonal corner phases contribute 2 Re ζ. -/
theorem cubic_determinant (u v w ζ t : ℂ)
    (hζ : conj ζ * ζ = 1) (ht : ζ + conj ζ = -t) :
    Matrix.det !![u, 1, conj ζ; 1, v, 1; ζ, 1, w] = u*v*w-u-v-w-t := by
  rw [Matrix.det_fin_three]
  change u*v*w-u*1*1-1*1*w+1*1*ζ+conj ζ*1*1-conj ζ*v*ζ = _
  calc
    _ = u*v*w-u-w+(ζ + conj ζ)-v*(conj ζ*ζ) := by ring
    _ = _ := by rw [ht, hζ]; ring

def cubic (u v w : ℝ) : ℝ := u*v*w-u-v-w

def cubicSlope (u v w : ℝ) : ℝ := (u*v-1)+(u*w-1)+(v*w-1)

/-- Derivative in the displacement p, translating all three factors. -/
theorem slope_formula (u v w : ℝ) :
    HasDerivAt (fun p : ℝ => cubic (p+u) (p+v) (p+w)) (cubicSlope u v w) 0 := by
  have hu := (hasDerivAt_id (0:ℝ)).add_const u
  have hv := (hasDerivAt_id (0:ℝ)).add_const v
  have hw := (hasDerivAt_id (0:ℝ)).add_const w
  have hp := ((((hu.mul hv).mul hw).sub hu).sub hv).sub hw
  have he : cubicSlope u v w =
      ((1*(0+v)+(0+u)*1)*(0+w)+(0+u)*(0+v)*1)-1-1-1 := by
    unfold cubicSlope
    ring
  rw [he]
  exact hp

/-- A direct algebraic proof of the root separation needed in 2871–2875.
The identity (uv-1)(uw-1) = u² + u P + 1 avoids spectral perturbation. -/
theorem cofactor_product {u v w : ℝ} (hp : |cubic u v w| ≤ 1) :
    3/4 ≤ (u*v-1)*(u*w-1) := by
  have hs : (cubic u v w)^2 ≤ 1 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) hp 2
    simpa only [sq_abs, one_pow] using ht
  have hid : (u*v-1)*(u*w-1) = u^2+u*cubic u v w+1 := by unfold cubic; ring
  rw [hid]
  nlinarith [sq_nonneg (2*u+cubic u v w)]

theorem derivative_gap {u v w : ℝ} (hp : |cubic u v w| ≤ 1) :
    1 ≤ |cubicSlope u v w| ∧ |u*v-1| ≤ |cubicSlope u v w| := by
  have h₁ := cofactor_product hp
  have h₂ : 3/4 ≤ (v*u-1)*(v*w-1) := cofactor_product
    (show |cubic v u w| ≤ 1 by rw [show cubic v u w = cubic u v w by unfold cubic; ring]; exact hp)
  have h₃ : 3/4 ≤ (w*u-1)*(w*v-1) := cofactor_product
    (show |cubic w u v| ≤ 1 by rw [show cubic w u v = cubic u v w by unfold cubic; ring]; exact hp)
  rw [mul_comm v u] at h₂
  rw [mul_comm w u, mul_comm w v] at h₃
  have hd : 1 + (u*v-1)^2 ≤ (cubicSlope u v w)^2 := by
    unfold cubicSlope
    nlinarith [sq_nonneg (u*w-1), sq_nonneg (v*w-1)]
  have hx : 1 + |u*v-1|^2 ≤ |cubicSlope u v w|^2 := by simpa only [sq_abs] using hd
  constructor
  · nlinarith [abs_nonneg (cubicSlope u v w), sq_nonneg |u*v-1|]
  · nlinarith [abs_nonneg (u*v-1), abs_nonneg (cubicSlope u v w)]

/-- When two of the separated factors have size ≥ δ|σ|, the inverse
branch Jacobian decays quadratically. The two factors can be permuted. -/
theorem quadratic_slope {u v w δ σ : ℝ} (hp : |cubic u v w| ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hu : δ*|σ| ≤ |u|) (hv : δ*|σ| ≤ |v|) :
    δ^2*(1+|σ|)^2 ≤ 6*|cubicSlope u v w| := by
  obtain ⟨h₁, h₂⟩ := derivative_gap hp
  have h₃ := mul_le_mul hu hv (by positivity) (abs_nonneg _)
  rw [← abs_mul] at h₃
  have h₄ : |u*v| ≤ |u*v-1|+1 := by
    simpa only [sub_add_cancel, abs_one] using abs_add_le (u*v-1) (1:ℝ)
  have hs : δ^2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (δ-δ*|σ|)]

/-- Lines 2871–2875. Pairwise separation of the slopes forces at least
two large factors. This proves a quantitative derivative estimate without
using asymptotics of the three eigenvalue branches. -/
theorem separated_slope {u v w δ σ : ℝ} (hp : |cubic u v w| ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (huv : 2*δ*|σ| ≤ |u-v|)
    (huw : 2*δ*|σ| ≤ |u-w|) (hvw : 2*δ*|σ| ≤ |v-w|) :
    δ^2*(1+|σ|)^2 ≤ 6*|cubicSlope u v w| := by
  have pair : ∀ a b : ℝ, 2*δ*|σ| ≤ |a-b| → |a| < δ*|σ| → δ*|σ| ≤ |b| := by
    intro a b hab ha
    have h : |a-b| ≤ |a|+|b| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
    linarith
  by_cases hu : δ*|σ| ≤ |u|
  · by_cases hv : δ*|σ| ≤ |v|
    · exact quadratic_slope hp hd hd' hu hv
    have hw := pair v w hvw (lt_of_not_ge hv)
    rw [show cubicSlope u v w = cubicSlope u w v by unfold cubicSlope; ring]
    rw [show cubic u v w = cubic u w v by unfold cubic; ring] at hp
    exact quadratic_slope hp hd hd' hu hw
  · have hv := pair u v huv (lt_of_not_ge hu)
    have hw := pair u w huw (lt_of_not_ge hu)
    rw [show cubicSlope u v w = cubicSlope v w u by unfold cubicSlope; ring]
    rw [show cubic u v w = cubic v w u by unfold cubic; ring] at hp
    exact quadratic_slope hp hd hd' hv hw

/-- A fixed choice of δ works for all p and σ. -/
theorem uniform_slope {a b c δ σ p : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hab : 2*δ ≤ |a-b|) (hac : 2*δ ≤ |a-c|) (hbc : 2*δ ≤ |b-c|)
    (hp : |cubic (p+a*σ) (p+b*σ) (p+c*σ)| ≤ 1) :
    δ^2*(1+|σ|)^2 ≤ 6*|cubicSlope (p+a*σ) (p+b*σ) (p+c*σ)| := by
  have pair : ∀ x y : ℝ, 2*δ ≤ |x-y| → 2*δ*|σ| ≤ |p+x*σ-(p+y*σ)| := by
    intro x y h
    rw [show p+x*σ-(p+y*σ) = (x-y)*σ by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  exact separated_slope hp hd hd' (pair a b hab) (pair a c hac) (pair b c hbc)

/-- The central decreasing branch, the left increasing branch, and the
right increasing branch, in terms of the first and second derivatives. -/
def sameBranch (d e X Y : ℝ) : Prop :=
  (d ≤ 0 ∧ e ≤ 0) ∨ (0 ≤ d ∧ 0 ≤ e ∧ (Y ≤ 0 ∨ 0 ≤ X))

/-- Line 2876. A secant identity gives the diameter bound on each branch.
Here u,v,w are evaluated at p, t=q-p≥0 and M=δ²(1+|σ|)². -/
theorem branch_width {u v w t M : ℝ} (ht : 0 ≤ t)
    (hp : |cubic u v w| ≤ 1) (hq : |cubic (u+t) (v+t) (w+t)| ≤ 1)
    (hM : M ≤ 6 * |cubicSlope u v w|)
    (hM' : M ≤ 6 * |cubicSlope (u+t) (v+t) (w+t)|)
    (hb : sameBranch (cubicSlope u v w) (cubicSlope (u+t) (v+t) (w+t))
      (u+v+w) (u+v+w+3*t)) :
    M*t ≤ 12 := by
  let s := cubicSlope u v w + t*(u+v+w+t)
  have hs : cubic (u+t) (v+t) (w+t) - cubic u v w = s*t := by
    unfold s cubicSlope cubic
    ring
  have he : cubicSlope (u+t) (v+t) (w+t) = cubicSlope u v w + 2*t*(u+v+w)+3*t^2 := by
    unfold cubicSlope
    ring
  have hdiff : |s*t| ≤ 2 := by
    rw [← hs, abs_le]
    constructor <;> linarith [(abs_le.mp hp).1, (abs_le.mp hp).2, (abs_le.mp hq).1, (abs_le.mp hq).2]
  have hsec : M ≤ 6 * |s| := by
    rcases hb with ⟨hd, he'⟩ | ⟨hd, he', h | h⟩
    · rw [abs_of_nonpos hd] at hM
      rw [abs_of_nonpos he'] at hM'
      have hn := neg_le_abs s
      unfold s at hn ⊢
      nlinarith [sq_nonneg t]
    · rw [abs_of_nonneg he'] at hM'
      have hn := le_abs_self s
      have hx : u+v+w+2*t ≤ 0 := by linarith
      unfold s at hn ⊢
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hx]
    · rw [abs_of_nonneg hd] at hM
      have hn := le_abs_self s
      unfold s at hn ⊢
      nlinarith [mul_nonneg ht (add_nonneg h ht)]
  rw [abs_mul, abs_of_nonneg ht] at hdiff
  linarith [mul_le_mul_of_nonneg_right hsec ht]

/-- Cover a set of diameter W by an interval centered at any of its
points. No choice of measurable centers in the parameter σ is needed. -/
theorem volume_from_width (S : Set ℝ) (W : ℝ)
    (h : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → q-p ≤ W) :
    volume S ≤ ENNReal.ofReal (2*W) := by
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
  · simp [hS]
  have hsub : S ⊆ Icc (x-W) (x+W) := by
    intro p hp
    rcases le_total p x with hpx | hxp
    · have h' := h p hp x hx hpx
      exact ⟨by linarith, by linarith⟩
    · have h' := h x hx p hp hxp
      exact ⟨by linarith, by linarith⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Icc, show x+W-(x-W) = 2*W by ring]

/-- The three branch widths give an integrable majorant for the fiber. -/
theorem fiber_volume {a b c δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hab : 2*δ ≤ |a-b|) (hac : 2*δ ≤ |a-c|) (hbc : 2*δ ≤ |b-c|) (σ : ℝ) :
    volume {p : ℝ | |cubic (p+a*σ) (p+b*σ) (p+c*σ)| ≤ 1} ≤
      ENNReal.ofReal ((72/δ^2)*(1+σ^2)⁻¹) := by
  let S := {p : ℝ | |cubic (p+a*σ) (p+b*σ) (p+c*σ)| ≤ 1}
  let D := fun p : ℝ => cubicSlope (p+a*σ) (p+b*σ) (p+c*σ)
  let X := fun p : ℝ => (p+a*σ)+(p+b*σ)+(p+c*σ)
  let W := (12/δ^2)*(1+σ^2)⁻¹
  have hw : 0 < W := by unfold W; positivity
  have bound : ∀ T : Set ℝ, T ⊆ S →
      (∀ p ∈ T, ∀ q ∈ T, sameBranch (D p) (D q) (X p) (X q)) →
      volume T ≤ ENNReal.ofReal (2*W) := by
    intro T hsub hbranch
    apply volume_from_width
    intro p hp q hq hpq
    have h₁ : |cubic (p+a*σ) (p+b*σ) (p+c*σ)| ≤ 1 := hsub hp
    have h₂ : |cubic (q+a*σ) (q+b*σ) (q+c*σ)| ≤ 1 := hsub hq
    have h₃ := uniform_slope hd.le hd' hab hac hbc h₁
    have h₄ := uniform_slope hd.le hd' hab hac hbc h₂
    have h₅ := hbranch p hp q hq
    unfold D X at h₅
    have hshift : ∀ d : ℝ, q+d*σ = p+d*σ+(q-p) := fun _ => by ring
    rw [hshift a, hshift b, hshift c] at h₂ h₄ h₅
    rw [show (p+a*σ+(q-p))+(p+b*σ+(q-p))+(p+c*σ+(q-p)) =
      (p+a*σ)+(p+b*σ)+(p+c*σ)+3*(q-p) by ring] at h₅
    have ht := branch_width (sub_nonneg.mpr hpq) h₁ h₂ h₃ h₄ h₅
    have hx : 1+σ^2 ≤ (1+|σ|)^2 := by nlinarith [sq_abs σ, abs_nonneg σ]
    unfold W
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    calc
      _ = δ^2*(1+σ^2)*(q-p) := by ring
      _ ≤ δ^2*(1+|σ|)^2*(q-p) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) (sub_nonneg.mpr hpq)
      _ ≤ 12 := ht
  let L := {p ∈ S | 0 ≤ D p ∧ X p ≤ 0}
  let M := {p ∈ S | D p ≤ 0}
  let R := {p ∈ S | 0 ≤ D p ∧ 0 ≤ X p}
  have hL := bound L (fun _ h => h.1)
    (fun _ hp _ hq => Or.inr ⟨hp.2.1, hq.2.1, Or.inl hq.2.2⟩)
  have hM := bound M (fun _ h => h.1) (fun _ hp _ hq => Or.inl ⟨hp.2, hq.2⟩)
  have hR := bound R (fun _ h => h.1)
    (fun _ hp _ hq => Or.inr ⟨hp.2.1, hq.2.1, Or.inr hp.2.2⟩)
  have hsub : S ⊆ L ∪ M ∪ R := by
    intro p hp
    rcases le_total (D p) 0 with h | h
    · exact Or.inl (Or.inr ⟨hp, h⟩)
    rcases le_total (X p) 0 with hx | hx
    · exact Or.inl (Or.inl ⟨hp, h, hx⟩)
    · exact Or.inr ⟨hp, h, hx⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hL hM)) hR).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold W
  congr 1 <;> ring

def band (a b c : ℝ) : Set Plane :=
  {z | |cubic (z 1+a*z 0) (z 1+b*z 0) (z 1+c*z 0)| ≤ 1}

theorem band_closed (a b c : ℝ) : IsClosed (band a b c) := by
  unfold band cubic
  exact isClosed_le (by fun_prop) continuous_const

/-- Line 2876. Use Tonelli in the plane and the integrability of
(1+σ²)⁻¹. All the constants here are independent of the fiber σ. -/
theorem band_finite {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    volume (band a b c) < ⊤ := by
  let δ := min 1 (min (|a-b|/2) (min (|a-c|/2) (|b-c|/2)))
  have hd : 0 < δ := by
    have h₁ := abs_pos.mpr (sub_ne_zero.mpr hab)
    have h₂ := abs_pos.mpr (sub_ne_zero.mpr hac)
    have h₃ := abs_pos.mpr (sub_ne_zero.mpr hbc)
    simp only [δ, lt_min_iff]
    exact ⟨zero_lt_one, by positivity, by positivity, by positivity⟩
  have hb : δ ≤ 1 ∧ δ ≤ |a-b|/2 ∧ δ ≤ |a-c|/2 ∧ δ ≤ |b-c|/2 := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hb
  have hm := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hs := (band_closed a b c).measurableSet
  rw [← hm.measure_preimage hs.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (hs.preimage hm.measurable)]
  have hi := integrable_inv_one_add_sq.const_mul (72/δ^2)
  have hfin : (∫⁻ σ : ℝ, ENNReal.ofReal ((72/δ^2)*(1+σ^2)⁻¹)) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ => by change 0 ≤ (72/δ^2)*(1+σ^2)⁻¹; positivity)).mpr hi
  refine lt_of_le_of_lt (lintegral_mono ?_) (lt_top_iff_ne_top.mpr hfin)
  intro σ
  exact fiber_volume (a := a) (b := b) (c := c) hd h₀ (by linarith) (by linarith) (by linarith) σ

/-- Lines 2909–2910. Taking all open half-spaces includes the boundary
directions by continuity. -/
theorem cone_from_lines {c ξ η : ℝ} (hc : 0 < c)
    (h : ∀ v : ℝ, |v| < 1/c → 0 ≤ v*ξ + η) :
    |ξ|/c ≤ η := by
  have hin : Ioo (-(1/c)) (1/c) ⊆ {v : ℝ | 0 ≤ v*ξ+η} := by
    intro v hv
    exact h v (abs_lt.mpr hv)
  have hcl : closure (Ioo (-(1/c)) (1/c)) ⊆ {v : ℝ | 0 ≤ v*ξ+η} :=
    closure_minimal hin (isClosed_le continuous_const (by fun_prop))
  have hl : -(1/c) < 1/c := neg_lt_self (by positivity)
  rw [closure_Ioo hl.ne] at hcl
  have hp : 0 ≤ -(1/c)*ξ+η := hcl ⟨le_rfl, hl.le⟩
  have hm : 0 ≤ (1/c)*ξ+η := hcl ⟨hl.le, le_rfl⟩
  rw [show |ξ|/c = |(1/c)*ξ| by rw [abs_mul, abs_of_pos (by positivity : 0 < 1/c)]; ring]
  rw [abs_le]
  constructor <;> linarith

/-- Line 2919. Fourier slicing localizes the first coordinate. -/
theorem slice_strip {c x η : ℝ} (hη : η ≠ 0) (h : |η*x| ≤ c*|η|) : |x| ≤ c := by
  rw [abs_mul, mul_comm c] at h
  exact le_of_mul_le_mul_left h (abs_pos.mpr hη)

/-- Line 2940. Distributional identities yield monomial moments.
Extend them to arbitrary polynomials by finite additivity. -/
theorem moments_linear {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ n : ℕ, (∫ x in a..b, f x * x^n) = 0) :
    ∀ p : ℝ[X], (∫ x in a..b, f x * p.eval x) = 0 := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add, mul_add]
    rw [intervalIntegral.integral_add (f := fun x => f x * p.eval x)
      (g := fun x => f x * q.eval x) ((hf.mul p.continuous).intervalIntegrable _ _)
      ((hf.mul q.continuous).intervalIntegrable _ _), hp, hq, add_zero]
  | monomial n r =>
    have he : ∀ x : ℝ, f x * (r * x^n) = r * (f x * x^n) := fun _ => by ring
    simp_rw [Polynomial.eval_monomial, he]
    rw [intervalIntegral.integral_const_mul, h n, mul_zero]

/-- Line 2942. A continuous slice with all polynomial moments zero vanishes,
including at both endpoints. This uses Mathlib's Weierstrass theorem. -/
theorem polynomial_moments {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hp : ∀ p : ℝ[X], (∫ t in a..b, f t * p.eval t) = 0) :
    ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  by_contra h
  let E := ∫ x in a..b, f x * f x
  have he : 0 < E := intervalIntegral.integral_pos hab (hf.mul hf).continuousOn
    (fun x _ => mul_self_nonneg _) ⟨t, ht, by simpa [pow_two] using sq_pos_of_ne_zero h⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  let B := |M|+1
  have hb : 0 < B := by unfold B; positivity
  have hba : 0 < b-a := sub_pos.mpr hab
  let ε := E / (2*B*(b-a))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨p, hclose⟩ := exists_polynomial_near_of_continuousOn a b f hf.continuousOn ε hε
  have hc : Continuous (fun x => f x * p.eval x) := hf.mul p.continuous
  have hbound : ‖∫ x in a..b, (f x*f x - f x*p.eval x)‖ ≤ B*ε*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab.le] at hx
    have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
    have hm : ‖f x‖ ≤ B := (hM x hx').trans (by unfold B; linarith [le_abs_self M])
    rw [← mul_sub, norm_mul, Real.norm_eq_abs (f x-p.eval x), abs_sub_comm]
    exact mul_le_mul hm (hclose x hx').le (abs_nonneg _) hb.le
  rw [intervalIntegral.integral_sub (f := fun x => f x * f x) ((hf.mul hf).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hp p, sub_zero, abs_of_pos hba] at hbound
  change ‖E‖ ≤ B*ε*(b-a) at hbound
  have hid : B*ε*(b-a) = E/2 := by unfold ε; field_simp
  rw [hid, Real.norm_eq_abs, abs_of_pos he] at hbound
  linarith

/-- Lines 2934–2942. The distributional moment computation is still needed
to obtain hp. Once it holds, polynomial density gives a compact rectangle. -/
theorem compact_from_moments {q : Plane → ℝ} {c P : ℝ} (hc : 0 < c)
    (hs : tsupport q ⊆ {z : Plane | |z 0| ≤ c})
    (hcont : ∀ y : ℝ, Continuous (fun x : ℝ => q !₂[x, y]))
    (hp : ∀ y : ℝ, P < |y| → ∀ n : ℕ, (∫ x in (-c)..c, q !₂[x, y] * x^n) = 0) :
    HasCompactSupport q := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (Real.sqrt (c^2+P^2)))
  intro z hz
  by_contra hne
  have hz' : z ∈ tsupport q := subset_closure (show z ∈ Function.support q from hne)
  have h0 : |z 0| ≤ c := hs hz'
  have h1 : |z 1| ≤ P := by
    by_contra! hy
    have hh := polynomial_moments (neg_lt_self hc) (hcont (z 1))
      (moments_linear (hcont (z 1)) (hp (z 1) hy))
      (z 0) (abs_le.mp h0)
    have heq : (!₂[z 0, z 1] : Plane) = z := by ext i; fin_cases i <;> rfl
    exact hne (heq ▸ hh)
  apply hz
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  exact Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (by simpa using h0) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (by simpa using h1) 2))

/-- Final assembly for B.1, assuming the Cauchy-integral construction,
decay, line Fourier estimates and identification of the slices. -/
theorem area_from_slices {q : Plane → ℝ} {G : Plane → ℂ} {c P : ℝ} {r D : ℕ}
    (hc : 0 < c) (hq : ContDiff ℝ r q)
    (hs : tsupport q ⊆ {z : Plane | |z 0| ≤ c})
    (hcont : ∀ y : ℝ, Continuous (fun x : ℝ => q !₂[x, y]))
    (hp : ∀ y : ℝ, P < |y| → ∀ n : ℕ, (∫ x in (-c)..c, q !₂[x, y] * x^n) = 0)
    (hline : ∀ s : Plane, lineIntegral q s = (G s).im)
    (hnz : ∃ s, (G s).im ≠ 0)
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h₁ : a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ ≠ c₁) (h₂ : a₂ ≠ b₂ ∧ a₂ ≠ c₂ ∧ b₂ ≠ c₂)
    (hvanish : ∀ s ∉ band a₁ b₁ c₁ ∪ band a₂ b₂ c₂, (G s).im = 0)
    (hhalf : ∀ ξ ∈ tsupport (hat G), ∀ v : ℝ, |v| < 1/c → 0 ≤ v * ξ 0 + ξ 1)
    (hG : ContDiff ℝ D G) (hdec : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ D, ∀ z : Plane,
      ‖iteratedFDeriv ℝ i G z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹) :
    AreaWitness c r D q G := by
  refine ⟨?_, hq, compact_from_moments hc hs hcont hp, hs, ?_, hline, ?_, hG, hdec⟩
  · intro he
    obtain ⟨s, hs'⟩ := hnz
    apply hs'
    rw [← hline, he]
    simp [lineIntegral]
  · have hu := band_finite h₁.1 h₁.2.1 h₁.2.2
    have hv := band_finite h₂.1 h₂.2.1 h₂.2.2
    have hsub : tsupport (lineIntegral q) ⊆ band a₁ b₁ c₁ ∪ band a₂ b₂ c₂ := by
      apply closure_minimal _ ((band_closed _ _ _).union (band_closed _ _ _))
      intro s hs'
      by_contra he
      exact hs' ((hline s).trans (hvanish s he))
    exact (measure_mono hsub).trans_lt (measure_union_lt_top hu hv)
  · intro ξ hξ
    exact cone_from_lines hc (hhalf ξ hξ)

/-! ## Real travel times (2953–3004) -/

abbrev MetricJet := ℕ → Plane → ℝ
abbrev PhaseJet := ℕ → Plane → ℝ → ℂ

def direction (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

def metricValue (μ : MetricJet) (J : ℕ) (z : Plane) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J+1), u^j * μ j z

def basisVec (i : Fin 2) : Plane := if i = 0 then !₂[1, 0] else !₂[0, 1]

/-- Complex bilinear eikonal equation. No conjugation is inserted. -/
def Eikonal (μ : MetricJet) (Φ : PhaseJet) (J : ℕ) : Prop :=
  ∀ j ≤ J, ∀ z ∈ Metric.ball (0 : Plane) (1/2), ∀ θ : ℝ,
    (∑ i ∈ Finset.range (j+1), ∑ l : Fin 2,
      (fderiv ℝ (fun w => Φ i w θ) z (basisVec l)) * (fderiv ℝ (fun w => Φ (j-i) w θ) z (basisVec l))) =
      (μ j z : ℂ)

/-- The correction has no constant term. Its coefficients a j can be
complex. Angular derivatives will only be evaluated at the real angle θ. -/
def correction (J : ℕ) (a : ℕ → ℂ) : ℂ[X] :=
  ∑ i ∈ Finset.range J, Polynomial.C (a (i+1)) * Polynomial.X^(i+1)

/-- Coefficient j of the angular derivative of order d of the phase
difference after substituting θ + correction. Use d = 1 for stationarity
and d = 0 for the critical value. -/
def substituted (Φ : PhaseJet) (J : ℕ) (z z' : Plane) (θ : ℝ) (a : ℕ → ℂ)
    (d j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (j+1), ∑ n ∈ Finset.range (j-i+1),
    ((correction J a)^n).coeff (j-i) *
      iteratedDeriv (n+d) (fun u : ℝ => Φ i z' u - Φ i z u) θ / (n.factorial : ℂ)

theorem correction_zero (J : ℕ) (a : ℕ → ℂ) : (correction J a).coeff 0 = 0 := by
  simp [correction, Polynomial.coeff_C_mul_X_pow]

theorem correction_coeff {J j : ℕ} (a : ℕ → ℂ) (hj : 1 ≤ j) (hj' : j ≤ J) :
    (correction J a).coeff j = a j := by
  cases j with
  | zero => omega
  | succ i =>
    unfold correction
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (show i < J by omega))]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro k _ hki
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

/-- Two corrections with equal lower coefficients differ at order j
only in the first power. The zero constant term is essential. -/
theorem correction_power {J j : ℕ} {a b : ℕ → ℂ} (hj : j ≤ J)
    (hab : ∀ i < j, a i = b i) (n k : ℕ) (hk : k ≤ j) (h : k < j ∨ n ≠ 1) :
    ((correction J b)^n).coeff k = ((correction J a)^n).coeff k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      have hk' : k < j := h.resolve_right (by simp)
      rw [pow_one, pow_one]
      by_cases h0 : k = 0
      · rw [h0, correction_zero, correction_zero]
      rw [correction_coeff (j := k) (J := J) b (by omega) (hk.trans hj), correction_coeff (j := k) (J := J) a (by omega) (hk.trans hj),
        hab k hk']
    | succ n =>
      rw [pow_succ (correction J b) (n+1), pow_succ (correction J a) (n+1),
        Polynomial.coeff_mul, Polynomial.coeff_mul]
      apply Finset.sum_congr rfl
      rintro ⟨r,s⟩ hrs
      have he : r+s = k := by simpa using hrs
      change ((correction J b)^(n+1)).coeff r * (correction J b).coeff s =
        ((correction J a)^(n+1)).coeff r * (correction J a).coeff s
      by_cases h₁ : s = 0
      · rw [h₁, correction_zero, correction_zero, mul_zero, mul_zero]
      by_cases h₂ : r = 0
      · rw [h₂, pow_succ, pow_succ (correction J a) n, Polynomial.mul_coeff_zero,
          Polynomial.mul_coeff_zero, correction_zero, correction_zero, mul_zero, mul_zero,
          zero_mul, zero_mul]
      rw [ih r (by omega) (Or.inl (by omega)), correction_coeff (j := s) (J := J) b (by omega) (by omega),
        correction_coeff (j := s) (J := J) a (by omega) (by omega), hab s (by omega)]

/-- In the substituted angular derivative, the only term affected by a
new coefficient is (i,n)=(0,1). This proves the triangular recursion at
the actual substituted polynomial, including its sign. -/
theorem stationarity_step (Φ : PhaseJet) {J j : ℕ} (z z' : Plane) (θ : ℝ) (L : ℂ)
    (hd : iteratedDeriv 2 (fun u : ℝ => Φ 0 z' u - Φ 0 z u) θ = -L)
    (hj : 1 ≤ j) (hj' : j ≤ J) (a b : ℕ → ℂ) (hab : ∀ i < j, a i = b i) :
    substituted Φ J z z' θ b 1 j - substituted Φ J z z' θ a 1 j = -L * (b j - a j) := by
  unfold substituted
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (show 0 < j+1 by omega))]
  · simp only [Nat.sub_zero]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (show 1 < j+1 by omega))]
    · rw [pow_one, pow_one, correction_coeff b hj hj', correction_coeff a hj hj', hd]
      norm_num <;> ring
    · intro n _ hn
      rw [correction_power hj' hab n j le_rfl (Or.inr hn), sub_self]
  · intro i _ hi
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro n _
    rw [correction_power hj' hab n (j-i) (by omega) (Or.inl (by omega))]

/-- Intrinsic distance on the closed disk, expressed as the infimum over
C¹ curves. Positivity of the metric is needed to use it as a distance. -/
def diskDistance (μ : MetricJet) (J : ℕ) (z z' : Plane) (u : ℝ) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → Plane,
    ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0 = z ∧ γ 1 = z' ∧
    MapsTo γ (Icc 0 1) (Metric.closedBall (0 : Plane) (1/3)) ∧
    L = ∫ t in (0:ℝ)..1, Real.sqrt (metricValue μ J (γ t) u) *
      ‖derivWithin γ (Icc 0 1) t‖}

def distanceCoeff (d : ℝ → ℝ) (j : ℕ) : ℝ :=
  iteratedDeriv j d 0 / (j.factorial : ℝ)

/-- All coefficients beyond J are ignored. O_* controls the spatial
derivatives at each t-derivative order. The metric coefficients are real. -/
def TravelInput (J : ℕ) (m : ℝ) (μ : ℝ → MetricJet) (Φ : ℝ → PhaseJet) : Prop :=
  1 ≤ J ∧ 5 ≤ m ∧ ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀,
    (∀ j ≤ J, ContDiffOn ℝ (J+3 : ℕ) (μ h j) (Metric.ball (0 : Plane) (1/2)) ∧
      ContDiffOn ℝ (J+3 : ℕ) (fun p : Plane × ℝ => Φ h j p.1 p.2)
        ((Metric.ball (0 : Plane) (1/2)) ×ˢ Set.univ) ∧
      ∀ z ∈ Metric.ball (0 : Plane) (1/2), Function.Periodic (Φ h j z) (2*Real.pi)) ∧
    (∀ z ∈ Metric.ball (0 : Plane) (1/2), ∀ θ : ℝ, Φ h 0 z θ = (inner ℝ z (direction θ) : ℂ)) ∧
    Eikonal (μ h) (Φ h) J ∧
    ∀ i ≤ J+1, ∀ j ≤ J+2, ∀ z ∈ Metric.ball (0 : Plane) (1/2), ∀ t : ℝ, |t| ≤ 1 →
      ‖iteratedFDeriv ℝ j (fun w : Plane =>
        iteratedDeriv i (fun s : ℝ => metricValue (μ h) J w (s/h) - 1) t) z‖ ≤
          C * h^(m-1-(j:ℝ))

def TravelConclusion (J : ℕ) (μ : ℝ → MetricJet) (Φ : ℝ → PhaseJet) : Prop :=
  (∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀,
    ∀ z ∈ Metric.closedBall (0 : Plane) (1/3), ∀ z' ∈ Metric.closedBall (0 : Plane) (1/3),
      z ≠ z' → ∀ θ : ℝ, ‖z'-z‖ • direction θ = z'-z →
      ContDiffAt ℝ J (diskDistance (μ h) J z z') 0 ∧
      ∃ a : ℕ → ℂ, (∀ j ≤ J, substituted (Φ h) J z z' θ a 1 j = 0) ∧
        ∀ j ≤ J, substituted (Φ h) J z z' θ a 0 j =
          (distanceCoeff (diskDistance (μ h) J z z') j : ℂ)) ∧
  ∀ c₀ : ℝ, 0 < c₀ → ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀,
    ∀ z ∈ Metric.closedBall (0 : Plane) (1/3), ∀ z' ∈ Metric.closedBall (0 : Plane) (1/3),
      c₀ ≤ ‖z'-z‖ →
      let d := diskDistance (μ h) J z z'
      |d 1 - ∑ j ∈ Finset.range (J+1), distanceCoeff d j| ≤ C * h^(J+1)

/-- Open target, Lemma B.2 (2953–2968). -/
def RealTravelGoal : Prop :=
  ∀ J m μ Φ, TravelInput J m μ Φ → TravelConclusion J μ Φ

/-- Line 2972. Triangular stationarity equations with leading coefficient
-L determine each new coefficient without changing the lower ones. -/
theorem solve_stationarity (E : ℕ → (ℕ → ℂ) → ℂ) (L : ℂ) (hL : L ≠ 0)
    (J : ℕ) (h₀ : ∀ a, E 0 a = 0)
    (ht : ∀ j, 1 ≤ j → j ≤ J → ∀ a b : ℕ → ℂ, (∀ i < j, a i = b i) →
      E j b - E j a = -L * (b j - a j)) :
    ∃ a : ℕ → ℂ, ∀ j ≤ J, E j a = 0 := by
  have step : ∀ n ≤ J, ∃ a : ℕ → ℂ, ∀ j ≤ n, E j a = 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨0, fun j hj => by rw [show j = 0 by omega]; exact h₀ _⟩
    | succ n ih =>
      intro hn
      obtain ⟨a, ha⟩ := ih (by omega)
      let b := fun i => if i = n+1 then a i + E (n+1) a / L else a i
      have same : ∀ i < n+1, a i = b i := by
        intro i hi
        simp [b, hi.ne]
      refine ⟨b, ?_⟩
      intro j hj
      by_cases hj0 : j = 0
      · rw [hj0]
        exact h₀ _
      by_cases hjn : j = n+1
      · subst j
        have h := ht (n+1) (by omega) hn a b same
        have hb : b (n+1) - a (n+1) = E (n+1) a / L := by simp [b]
        rw [hb, neg_mul, mul_div_cancel₀ _ hL] at h
        exact sub_eq_iff_eq_add.mp h |>.trans (neg_add_cancel _)
      · have h := ht j (by omega) (by omega) a b (fun i hi => same i (by omega))
        rw [← same j (by omega), sub_self, mul_zero, ha j (by omega), sub_zero] at h
        exact h
  exact step J le_rfl

/-- Lines 2976–2989. A transport system is triangular when equal lower
coefficients give equal source terms on the next segment. -/
def CommonTransport (J : ℕ) (v w : ℕ → ℝ → ℂ) : Prop :=
  ∀ j ≤ J, v j 0 = w j 0 ∧
    ((∀ i < j, EqOn (v i) (w i) (Icc 0 1)) → ∀ t ∈ Icc (0:ℝ) 1,
      ∃ d : ℂ, HasDerivWithinAt (v j) d (Icc 0 1) t ∧
        HasDerivWithinAt (w j) d (Icc 0 1) t)

theorem transport_unique {J : ℕ} {v w : ℕ → ℝ → ℂ} (h : CommonTransport J v w) :
    ∀ j ≤ J, EqOn (v j) (w j) (Icc 0 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    obtain ⟨he, hd⟩ := h j hj
    have hs : ∀ i < j, EqOn (v i) (w i) (Icc 0 1) :=
      fun i hi => ih i hi (hi.le.trans hj)
    have hz : ∀ t ∈ Icc (0:ℝ) 1,
        HasDerivWithinAt (v j - w j) (0:ℂ) (Icc 0 1) t := by
      intro t ht
      obtain ⟨d, hv, hw⟩ := hd hs t ht
      simpa only [sub_self] using hv.sub hw
    intro t ht
    have hbound := norm_image_sub_le_of_norm_deriv_le_segment'
      (f' := fun _ => (0 : ℂ)) (C := 0) hz (fun _ _ => by simp) t ht
    simpa only [Pi.sub_apply, he, sub_self, sub_zero, zero_mul, norm_le_zero_iff,
      sub_eq_zero] using hbound

def chord (z z' : Plane) (t : ℝ) : Plane := z + t • (z'-z)

/-- Line 2971. The Euclidean leading phase evaluated at the two ends
of a fraction t of the chord, with L measured along the entire chord. -/
theorem chord_cosine (z z' : Plane) (θ t u : ℝ)
    (hdir : ‖z'-z‖ • direction θ = z'-z) :
    inner ℝ (chord z z' t) (direction u) - inner ℝ z (direction u) =
      (t * ‖z'-z‖) * Real.cos (u-θ) := by
  have hcos : inner ℝ (direction θ) (direction u) = Real.cos (u-θ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change Real.cos u * Real.cos θ + Real.sin u * Real.sin θ = _
    exact (Real.cos_sub u θ).symm
  have h : inner ℝ (z'-z) (direction u) = ‖z'-z‖ * Real.cos (u-θ) := by
    calc
      _ = inner ℝ (‖z'-z‖ • direction θ) (direction u) :=
        congrArg (fun x => inner ℝ x (direction u)) hdir.symm
      _ = _ := by rw [real_inner_smul_left, hcos]
  rw [chord, inner_add_left, real_inner_smul_left, h]
  ring

/-- The first two derivatives of the leading angular phase give the
initial zero and the nonzero divisor in the formal implicit equation. -/
theorem leading_derivatives (L θ : ℝ) :
    let f := fun u : ℝ => ((L * Real.cos (u-θ) : ℝ) : ℂ)
    iteratedDeriv 1 f θ = 0 ∧ iteratedDeriv 2 f θ = -(L : ℂ) := by
  let f := fun u : ℝ => ((L * Real.cos (u-θ) : ℝ) : ℂ)
  let g := fun u : ℝ => (((-L) * Real.sin (u-θ) : ℝ) : ℂ)
  have h₁ : deriv f = g := by
    funext u
    have hu := (((hasDerivAt_id u).sub_const θ).cos.const_mul L).ofReal_comp
    simpa [f, g] using hu.deriv
  have h₂ : deriv g θ = -(L : ℂ) := by
    have hu := (((hasDerivAt_id θ).sub_const θ).sin.const_mul (-L)).ofReal_comp
    simpa [g] using hu.deriv
  change iteratedDeriv 1 f θ = 0 ∧ iteratedDeriv (1+1) f θ = -(L : ℂ)
  rw [iteratedDeriv_succ (n := 1) (f := f), iteratedDeriv_one, h₁, h₂]
  simp [g]

def phaseAlong (Φ : PhaseJet) (J : ℕ) (z z' : Plane) (θ : ℝ)
    (a : ℝ → ℕ → ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  substituted Φ J z (chord z z' t) θ (a t) 0 j

def distanceAlong (μ : MetricJet) (J : ℕ) (z z' : Plane) (j : ℕ) (t : ℝ) : ℂ :=
  (distanceCoeff (diskDistance μ J z (chord z z' t)) j : ℂ)

/-- Construct the angle jets on the entire chord and apply uniqueness
along that same chord. Eikonal expansion and first variation must give
the shared transport equations. The diagonal needs no angular equation. -/
theorem critical_value_from_transport (μ : MetricJet) (Φ : PhaseJet) (J : ℕ)
    (z z' : Plane) (θ : ℝ) (hL : 0 < ‖z'-z‖)
    (hdir : ‖z'-z‖ • direction θ = z'-z)
    (hbase : ∀ t ∈ Icc (0:ℝ) 1, ∀ u : ℝ, Φ 0 (chord z z' t) u =
      (inner ℝ (chord z z' t) (direction u) : ℂ))
    (hflow : ∀ a : ℝ → ℕ → ℂ, (∀ t ∈ Ioc (0:ℝ) 1, ∀ j ≤ J,
      substituted Φ J z (chord z z' t) θ (a t) 1 j = 0) →
      CommonTransport J (phaseAlong Φ J z z' θ a) (distanceAlong μ J z z')) :
    ∃ a : ℕ → ℂ, (∀ j ≤ J, substituted Φ J z z' θ a 1 j = 0) ∧
      ∀ j ≤ J, substituted Φ J z z' θ a 0 j = (distanceCoeff (diskDistance μ J z z') j : ℂ) := by
  classical
  have hsol : ∀ t : ℝ, ∃ a : ℕ → ℂ, t ∈ Ioc (0:ℝ) 1 →
      ∀ j ≤ J, substituted Φ J z (chord z z' t) θ a 1 j = 0 := by
    intro t
    by_cases h : t ∈ Ioc (0:ℝ) 1
    · have hp : ((t * ‖z'-z‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos h.1 hL).ne'
      have hf : (fun u : ℝ => Φ 0 (chord z z' t) u - Φ 0 z u) =
          (fun u : ℝ => ((t * ‖z'-z‖ * Real.cos (u-θ) : ℝ) : ℂ)) := by
        funext u
        have hz := hbase 0 ⟨le_rfl, zero_le_one⟩ u
        rw [show chord z z' 0 = z by simp [chord]] at hz
        rw [hbase t ⟨h.1.le, h.2⟩ u, hz, ← Complex.ofReal_sub, chord_cosine z z' θ t u hdir]
      have hder := leading_derivatives (t * ‖z'-z‖) θ
      dsimp only at hder
      rw [← hf] at hder
      have h₀ : ∀ a, substituted Φ J z (chord z z' t) θ a 1 0 = 0 := by
        intro a
        simpa [substituted] using hder.1
      obtain ⟨a, ha⟩ := solve_stationarity
        (fun j a => substituted Φ J z (chord z z' t) θ a 1 j)
        _ hp J h₀
          (fun _ hj hj' => stationarity_step Φ z (chord z z' t) θ _ hder.2 hj hj')
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose a ha using hsol
  have hc := hflow a ha
  have hz : chord z z' 1 = z' := by unfold chord; rw [one_smul]; abel
  refine ⟨a 1, ?_, ?_⟩
  · simpa only [hz] using ha 1 ⟨zero_lt_one, le_rfl⟩
  · intro j hj
    have he := transport_unique hc j hj (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    simpa only [phaseAlong, distanceAlong, hz] using he

/-- Absorb the top variation after the zero-endpoint ODE estimate.
The parameter δ includes the inverse second derivative norm. -/
theorem variation_absorption {v a M C δ : ℝ} (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hinv : v ≤ C*a) (hode : a ≤ δ*v + M) (hsmall : C*δ ≤ 1/2) :
    v ≤ 2*C*M := by
  linarith [mul_le_mul_of_nonneg_left hode hC, mul_le_mul_of_nonneg_right hsmall hv]

/-- Lines 2991–3003. d is the distance in parameter λ,
g t = d (t/h). Taylor's theorem at t=h and the derivative scaling give
a uniform error at λ=1. Only the distance regularity estimates are inputs. -/
theorem travel_taylor {J : ℕ} {g d : ℝ → ℝ} {h C : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hd : d = fun t => g (h*t))
    (hjet : ∀ j ≤ J, ContDiffAt ℝ j d 0 ∧ ContDiffOn ℝ j g (Icc 0 h))
    (hs : ContDiffOn ℝ (J+1 : ℕ) g (Icc 0 h))
    (hC : ∀ t ∈ Icc 0 h, ‖iteratedDerivWithin (J+1) g (Icc 0 h) t‖ ≤ C) :
    |d 1 - ∑ j ∈ Finset.range (J+1), distanceCoeff d j| ≤
      C * h^(J+1) / (J.factorial : ℝ) := by
  have hm : MapsTo (h * ·) (Icc 0 h) (Icc 0 h) := by
    intro t ht
    exact ⟨mul_nonneg hh.le ht.1, (mul_le_of_le_one_left ht.1 hh').trans ht.2⟩
  have ht := taylor_mean_remainder_bound (n := J) hh.le hs (right_mem_Icc.mpr hh.le) hC
  have htay : taylorWithinEval g J (Icc 0 h) 0 h =
      ∑ j ∈ Finset.range (J+1), distanceCoeff d j := by
    rw [taylor_within_apply, sub_zero]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨h₁, h₂⟩ := hjet j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hzero : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
    have hscale := iteratedDerivWithin_comp_const_smul hzero (uniqueDiffOn_Icc hh) h₂ h hm
    rw [← hd, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh) h₁ hzero, mul_zero] at hscale
    rw [distanceCoeff, hscale, smul_eq_mul, smul_eq_mul]
    ring
  have h1 : d 1 = g h := by simp only [hd, mul_one]
  rw [htay, sub_zero, Real.norm_eq_abs] at ht
  rw [h1]
  exact ht

/-- Residual geometric hypotheses for B.2. The transport system involves
the actual distance and actual phase on every sub-chord. The second
condition is a uniform derivative bound in t, before Taylor expansion. -/
def DistanceInput (J : ℕ) (μ : ℝ → MetricJet) (Φ : ℝ → PhaseJet) : Prop :=
  (∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h ∈ Ioo 0 h₁,
    ∀ z ∈ Metric.closedBall (0 : Plane) (1/3), ∀ z' ∈ Metric.closedBall (0 : Plane) (1/3),
      z ≠ z' → ContDiffAt ℝ J (diskDistance (μ h) J z z') 0 ∧
        ∀ θ : ℝ, ‖z'-z‖ • direction θ = z'-z →
          ∀ a : ℝ → ℕ → ℂ, (∀ t ∈ Ioc (0:ℝ) 1, ∀ j ≤ J,
            substituted (Φ h) J z (chord z z' t) θ (a t) 1 j = 0) →
          CommonTransport J (phaseAlong (Φ h) J z z' θ a) (distanceAlong (μ h) J z z')) ∧
  ∀ c₀ : ℝ, 0 < c₀ → ∃ C h₁ : ℝ, 0 < C ∧ 0 < h₁ ∧ ∀ h ∈ Ioo 0 h₁,
    ∀ z ∈ Metric.closedBall (0 : Plane) (1/3), ∀ z' ∈ Metric.closedBall (0 : Plane) (1/3),
      c₀ ≤ ‖z'-z‖ →
      let d := diskDistance (μ h) J z z'
      ∃ g : ℝ → ℝ, d = (fun t => g (h*t)) ∧
        (∀ j ≤ J, ContDiffAt ℝ j d 0 ∧ ContDiffOn ℝ j g (Icc 0 h)) ∧
        ContDiffOn ℝ (J+1 : ℕ) g (Icc 0 h) ∧
        ∀ t ∈ Icc 0 h, ‖iteratedDerivWithin (J+1) g (Icc 0 h) t‖ ≤ C

/-- Conditional assembly for Lemma B.2. The eikonal equation and the
metric estimates still need to be used to construct DistanceInput. -/
theorem travel_from_paths {J : ℕ} {m : ℝ} {μ : ℝ → MetricJet} {Φ : ℝ → PhaseJet}
    (input : TravelInput J m μ Φ) (paths : DistanceInput J μ Φ) :
    TravelConclusion J μ Φ := by
  obtain ⟨_, _, _, h₀, _, hh₀, hphase⟩ := input
  obtain ⟨⟨h₁, hh₁, hflow⟩, hreg⟩ := paths
  constructor
  · refine ⟨min h₀ h₁, lt_min hh₀ hh₁, ?_⟩
    intro h hh z hz z' hz' hne θ hθ
    have hsmall := lt_min_iff.mp hh.2
    have hbase := (hphase h ⟨hh.1, hsmall.1⟩).2.1
    obtain ⟨hc, hf⟩ := hflow h ⟨hh.1, hsmall.2⟩ z hz z' hz' hne
    refine ⟨hc, critical_value_from_transport (μ h) (Φ h) J z z' θ
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) hθ ?_ (hf θ hθ)⟩
    intro t ht u
    have hm := (convex_closedBall (0 : Plane) (1/3)).add_smul_sub_mem hz hz' ht
    exact hbase _ (Metric.closedBall_subset_ball (by norm_num : (1:ℝ)/3 < 1/2) hm) u
  · intro c₀ hc₀
    obtain ⟨C, H, hC, hH, hg⟩ := hreg c₀ hc₀
    have hfac : 0 < (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
    refine ⟨C / J.factorial, min H 1, by positivity, lt_min hH zero_lt_one, ?_⟩
    intro h hh z hz z' hz' hdist
    have hsmall := lt_min_iff.mp hh.2
    obtain ⟨g, hd, hj, hs, hbound⟩ := hg h ⟨hh.1, hsmall.1⟩ z hz z' hz' hdist
    exact (travel_taylor hh.1 hsmall.2.le hd hj hs hbound).trans_eq (by ring)

/-! ## Phase transformations and comparison (3032–3231) -/

/-- Lines 3063–3072. At every order the common coefficient is constant in
angle and real, even though each individual phase may have complex coefficients. -/
theorem common_series (J : ℕ) (u v : ℕ → ℤ → ℂ)
    (hp : ∀ j ≤ J, ∀ k < 0, u j k = 0) (hm : ∀ j ≤ J, ∀ k > 0, v j k = 0)
    (hc : ∀ j ≤ J, v j 0 = conj (u j 0))
    (step : ∀ j ≤ J, (∀ i < j, u i = v i ∧ ∀ k ≠ 0, u i k = 0) → u j = v j) :
    ∀ j ≤ J, (u j = v j ∧ ∀ k ≠ 0, u j k = 0) ∧ (u j 0).im = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have he := step j hj (fun i hi => (ih i hi (hi.le.trans hj)).1)
    refine ⟨⟨he, ?_⟩, ?_⟩
    · intro k hk
      rcases lt_or_gt_of_ne hk with h | h
      · exact hp j hj k h
      · rw [he, hm j hj _ h]
    · have hh := hc j hj
      rw [← he] at hh
      have hi := congrArg Complex.im hh
      rw [Complex.conj_im] at hi
      linarith

/-- Lines 3229–3231. Competitors in both directions transfer the inner
distance error and the costs of the two outside segments. -/
theorem competitor_comparison {d₁ d₂ l₁ l₂ r₁ r₂ t₁ t₂ e f : ℝ}
    (h₁ : d₁ = l₁ + t₁ + r₁) (h₂ : d₂ = l₂ + t₂ + r₂)
    (c₁ : d₁ ≤ (l₂+f) + (t₂+e) + (r₂+f))
    (c₂ : d₂ ≤ (l₁+f) + (t₁+e) + (r₁+f)) :
    |d₁-d₂| ≤ e + 2*f := by
  rw [abs_le]
  constructor <;> linarith

#print axioms cubic_determinant
#print axioms slope_formula
#print axioms cofactor_product
#print axioms derivative_gap
#print axioms quadratic_slope
#print axioms separated_slope
#print axioms uniform_slope
#print axioms branch_width
#print axioms volume_from_width
#print axioms fiber_volume
#print axioms band_closed
#print axioms band_finite
#print axioms cone_from_lines
#print axioms slice_strip
#print axioms moments_linear
#print axioms polynomial_moments
#print axioms compact_from_moments
#print axioms area_from_slices
#print axioms correction_zero
#print axioms correction_coeff
#print axioms correction_power
#print axioms stationarity_step
#print axioms solve_stationarity
#print axioms transport_unique
#print axioms chord_cosine
#print axioms leading_derivatives
#print axioms critical_value_from_transport
#print axioms variation_absorption
#print axioms travel_taylor
#print axioms travel_from_paths
#print axioms common_series
#print axioms competitor_comparison

end Helmholtz.Concentration

end
