import Helmholtz.Bessel

/-!
Lemma 2.3 and the small-order input to Lemma 3.2.
H j t is the outgoing Hankel profile of nonnegative order j at positive t.
The integral below expands K₀ into its positive Laplace integral.
Its identification with the physical profile remains a separate obligation.
-/
noncomputable section
open MeasureTheory Set
open scoped Real Topology
namespace Helmholtz.Radial

abbrev Profile := ℕ → ℝ → ℂ
def quadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

def weight (j : ℕ) (x : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-(2*x*Real.sinh q.1*Real.cosh q.2)) * Real.cosh (2*j*q.1)

/-- Open special-function identity. No comparison or asymptotic estimate
is included. Integrability prevents an undefined integral from disappearing. -/
def Nicholson (H : Profile) : Prop :=
  ∀ (j : ℕ) (x : ℝ), 0 < x →
    IntegrableOn (weight j x) quadrant ∧
    ‖H j x‖ ^ 2 = 8 / π^2 * ∫ q in quadrant, weight j x q

/-- The first-order identities are specified at positive arguments only. -/
def nextD (H : Profile) (j : ℕ) (t : ℝ) : ℂ :=
  H j t - (((j+1 : ℕ) : ℝ) / t) • H (j+1) t

def Relations (H : Profile) : Prop :=
  (∀ t : ℝ, 0 < t → HasDerivAt (H 0) (-H 1 t) t) ∧
  ∀ (j : ℕ) (t : ℝ), 0 < t → HasDerivAt (H (j+1)) (nextD H j t) t

theorem weight_compare {i j : ℕ} {x y : ℝ} (hij : i ≤ j) (hxy : x ≤ y)
    {q : ℝ × ℝ} (hq : q ∈ quadrant) : weight i y q ≤ weight j x q := by
  have ht : 0 < q.1 := hq.1
  have hs : 0 ≤ Real.sinh q.1 := Real.sinh_nonneg_iff.mpr ht.le
  have hc := (Real.cosh_pos q.2).le
  have hj : (i : ℝ) ≤ j := by exact_mod_cast hij
  apply mul_le_mul _ _ (Real.cosh_pos _).le (Real.exp_pos _).le
  · apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 2*x ≤ 2*y) hs) hc)
  · apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) ht.le

theorem profile_compare {H : Profile} (h : Nicholson H) {i j : ℕ} {x y : ℝ}
    (hij : i ≤ j) (hx : 0 < x) (hxy : x ≤ y) : ‖H i y‖ ≤ ‖H j x‖ := by
  obtain ⟨hi, ei⟩ := h i y (hx.trans_le hxy)
  obtain ⟨hj, ej⟩ := h j x hx
  have he : ‖H i y‖ ^ 2 ≤ ‖H j x‖ ^ 2 := by
    rw [ei, ej]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact setIntegral_mono_on hi hj (measurableSet_Ioi.prod measurableSet_Ioi)
      (fun _ hq => weight_compare hij hxy hq)
  nlinarith [norm_nonneg (H i y), norm_nonneg (H j x)]

theorem radial_mono {H : Profile} (h : Nicholson H) (j : ℕ) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) : ‖H j y‖ ≤ ‖H j x‖ :=
  profile_compare h le_rfl hx hxy

theorem adjacent {H : Profile} (h : Nicholson H) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖H j x‖ ≤ ‖H (j+1) x‖ :=
  profile_compare h (Nat.le_succ j) hx le_rfl

theorem low_orders {H : Profile} (h : Nicholson H) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ k r : ℝ, a ≤ k → 4 ≤ r →
        ‖H 0 (k*r)‖ ≤ C ∧ ‖H 1 (k*r)‖ ≤ C := by
  refine ⟨1 + ‖H 1 (a*4)‖, by positivity, ?_⟩
  intro k r hk hr
  have hk' := ha.trans_le hk
  have hr' : 0 < r := by linarith
  have hx : a*4 ≤ k*r := mul_le_mul hk hr (by norm_num) hk'.le
  have hm := radial_mono h 1 (by positivity) hx
  exact ⟨(adjacent h 0 (by positivity)).trans (by linarith), by linarith⟩

theorem profile_continuous {H : Profile} (d : Relations H) (j : ℕ) :
    ContinuousOn (H j) (Ioi 0) := by
  intro x hx
  cases j with
  | zero => exact (d.1 x hx).continuousAt.continuousWithinAt
  | succ j => exact (d.2 j x hx).continuousAt.continuousWithinAt

theorem derivative_le {H : Profile} (h : Nicholson H) (d : Relations H)
    (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖deriv (H (j+1)) x‖ ≤ (1 + ((j+1 : ℕ) : ℝ) / x) * ‖H (j+1) x‖ := by
  rw [(d.2 j x hx).deriv, nextD]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, one_mul]
  exact add_le_add (adjacent h j hx) le_rfl

/-- Adjacent-order control gives a one-sided derivative estimate without
dividing by the amplitude of H. In particular it never assumes nonvanishing. -/
theorem mass_flux {H : Profile} (h : Nicholson H) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    inner ℝ (H (j+1) x) (nextD H j x) ≤
      (1 - ((j+1 : ℕ) : ℝ) / x) * ‖H (j+1) x‖ ^ 2 := by
  rw [nextD, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hi := real_inner_le_norm (H (j+1) x) (H j x)
  have hn := mul_le_mul_of_nonneg_left (adjacent h j hx) (norm_nonneg (H (j+1) x))
  nlinarith

/-- Positive-frequency high-mode inequality with an exponential integrating
factor. The constant is independent of both the order and the medium. -/
theorem weighted_mass {H : Profile} (h : Nicholson H) (d : Relations H)
    (j : ℕ) {x y a : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (ha : a ≤ 2 * (((j+1 : ℕ) : ℝ) / y - 1)) :
    Real.exp (a * (y-x)) * ‖H (j+1) y‖ ^ 2 ≤ ‖H (j+1) x‖ ^ 2 := by
  let F := fun t : ℝ => Real.exp (a * (t-x)) * ‖H (j+1) t‖ ^ 2
  have hd (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt F (Real.exp (a*(t-x)) *
        (a * ‖H (j+1) t‖ ^ 2 + 2 * inner ℝ (H (j+1) t) (nextD H j t))) t := by
    have hp := hx.trans_le ht.1
    have he := (((hasDerivAt_id' t).sub_const x).const_mul a).exp
    have hprod := he.mul (d.2 j t hp).norm_sq
    simp only [mul_one] at hprod
    convert hprod using 1 <;> first | rfl | ring
  have hF : AntitoneOn F (Icc x y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc x y := interior_subset ht
      have hp := hx.trans_le ht'.1
      rw [(hd t ht').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hq : ((j+1 : ℕ) : ℝ)/y ≤ ((j+1 : ℕ) : ℝ)/t :=
        div_le_div_of_nonneg_left (by positivity) hp ht'.2
      have hc : a ≤ 2 * (((j+1 : ℕ) : ℝ)/t - 1) := by linarith
      have hb := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖H (j+1) t‖)
      linarith [mass_flux h j hp]
  simpa only [F, sub_self, mul_zero, Real.exp_zero, one_mul] using
    hF (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

def gap (r R : ℝ) : ℝ := (R-r) / (2*R)

theorem gap_pos {r R : ℝ} (hr : 0 < r) (hrR : r < R) : 0 < gap r R := by
  have hR := hr.trans hrR
  exact div_pos (sub_pos.mpr hrR) (by positivity)

/-- Physical radii are fixed first. The cutoff 2 k R depends on frequency.
No lower bound on k apart from strict positivity is needed here. -/
theorem high_mode {H : Profile} (h : Nicholson H) (d : Relations H)
    {r R k : ℝ} (hr : 0 < r) (hrR : r < R) (hk : 0 < k)
    (j : ℕ) (hj : 2*k*R ≤ ((j+1 : ℕ) : ℝ)) :
    ‖H (j+1) (k*R)‖ ≤ Real.exp (-gap r R * ((j+1 : ℕ) : ℝ)) * ‖H (j+1) (k*r)‖ := by
  have hR := hr.trans hrR
  let m : ℝ := ((j+1 : ℕ) : ℝ)
  have ha : 2 ≤ m / (k*R) := (le_div_iff₀ (by positivity)).mpr (by dsimp [m]; linarith)
  have hb := weighted_mass h d j (x := k*r) (y := k*R) (a := m / (k*R))
    (by positivity) (mul_le_mul_of_nonneg_left hrR.le hk.le) (by change m/(k*R) ≤ 2*(m/(k*R)-1); linarith)
  have he : m/(k*R)*(k*R-k*r) = gap r R * m + gap r R * m := by
    unfold gap
    field_simp
    <;> ring
  rw [he, Real.exp_add, ← sq (Real.exp _), ← mul_pow] at hb
  have hl : Real.exp (gap r R * m) * ‖H (j+1) (k*R)‖ ≤ ‖H (j+1) (k*r)‖ := by
    nlinarith [norm_nonneg (H (j+1) (k*r)), norm_nonneg (H (j+1) (k*R)),
      Real.exp_pos (gap r R*m)]
  rw [neg_mul, Real.exp_neg, inv_mul_eq_div]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm, m] using hl)

theorem positive_mode {H : Profile} (h : Nicholson H) (d : Relations H)
    {r R k : ℝ} (hr : 0 < r) (hrR : r < R) (hk : 0 < k)
    (m : ℕ) (hm : 2*k*R ≤ (m : ℝ)) :
    ‖H m (k*R)‖ ≤ Real.exp (-gap r R * (m : ℝ)) * ‖H m (k*r)‖ := by
  cases m with
  | zero =>
    simp only [Nat.cast_zero] at hm
    have hR := hr.trans hrR
    exact ((not_le.mpr (by positivity : 0 < 2*k*R)) hm).elim
  | succ j => exact high_mode h d hr hrR hk j hm

#print axioms weight_compare
#print axioms profile_compare
#print axioms radial_mono
#print axioms adjacent
#print axioms low_orders
#print axioms profile_continuous
#print axioms derivative_le
#print axioms mass_flux
#print axioms weighted_mass
#print axioms gap_pos
#print axioms high_mode
#print axioms positive_mode

end Helmholtz.Radial
end
