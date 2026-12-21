import Helmholtz.Concentration

/-!
Appendix B.1, lines 2934–2942, classification C.
Use the identity ∂σ Mⱼ = ∂p Mⱼ₊₁ on the entire open strip |σ| < 1.
Differentiating one moment at a time needs only one continuous derivative of q,
even though the final assertion is simultaneous for all natural orders.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval
namespace Helmholtz.Concentration.Moments

def point (x y : ℝ) : Plane :=
  x • (!₂[1, 0] : Plane) + y • (!₂[0, 1] : Plane)

theorem point_eq (x y : ℝ) : point x y = (!₂[x, y] : Plane) := by
  ext i
  fin_cases i <;> simp [point]

def vertical (q : Plane → ℝ) (z : Plane) : ℝ :=
  fderiv ℝ q z (!₂[0,1] : Plane)

def moment (q : Plane → ℝ) (c : ℝ) (j : ℕ) (σ p : ℝ) : ℝ :=
  ∫ x in (-c)..c, q (point x (p + σ*x)) * x^j

/-- Lines 2935–2940. Differentiation on a compact rectangle in parameter
and abscissa. The bound may depend on the order and the differentiation point. -/
theorem differentiate {q : Plane → ℝ} (hq : ContDiff ℝ 1 q)
    {c : ℝ} (hc : 0 < c) (j : ℕ) (b e : ℝ → ℝ)
    (hb : Continuous b) (he : Continuous e) (t : ℝ) :
    HasDerivAt (fun u => ∫ x in (-c)..c, q (point x (b x + u*e x)) * x^j)
      (∫ x in (-c)..c, vertical q (point x (b x + t*e x)) * (e x * x^j)) t := by
  let F := fun u x : ℝ => q (point x (b x + u*e x)) * x^j
  let G := fun u x : ℝ => vertical q (point x (b x + u*e x)) * (e x * x^j)
  have hq₀ := hq.continuous
  have hv : Continuous (vertical q) :=
    (hq.continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.prodMk (continuous_const (y := (!₂[0,1] : Plane))))
  have hf (u : ℝ) : Continuous (F u) := by unfold F point; fun_prop
  have hg : Continuous (fun z : ℝ × ℝ => G z.1 z.2) := by unfold G point; fun_prop
  have hg' : Continuous (G t) := by unfold G point; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (t-1) (t+1) ×ˢ Icc (-c) c)).exists_bound_of_continuousOn hg.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (x₀ := t) (s := Icc (t-1) (t+1))
    (bound := fun _ => C) (μ := volume) (a := -c) (b := c)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun u => (hf u).aestronglyMeasurable)
    ((hf t).intervalIntegrable _ _) hg'.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · filter_upwards with x
    intro hx u hu
    rw [uIoc_of_le (neg_lt_self hc).le] at hx
    exact hC (u,x) ⟨hu,hx.1.le,hx.2⟩
  · filter_upwards with x
    intro _ u _
    have h₁ : HasDerivAt (fun v : ℝ => b x + v*e x) (e x) u := by
      simpa using ((hasDerivAt_id' u).mul_const (e x)).const_add (b x)
    have h₂ : HasDerivAt (fun v : ℝ => point x (b x + v*e x))
        (e x • (!₂[0,1] : Plane)) u :=
      (h₁.smul_const _).const_add (x • (!₂[1,0] : Plane))
    have h₃ := (((hq.differentiable_one (point x (b x + u*e x))).hasFDerivAt).comp_hasDerivAt u h₂).mul_const (x^j)
    simpa only [F, G, vertical, Function.comp_apply, map_smul, smul_eq_mul,
      mul_assoc, mul_left_comm] using h₃

/-- The two derivatives have the same integral. No differentiation of q
of order j+1 occurs. Original lines 2935–2940. -/
theorem moment_derivatives {q : Plane → ℝ} (hq : ContDiff ℝ 1 q)
    {c : ℝ} (hc : 0 < c) (j : ℕ) (σ p : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun s => moment q c j s p) d σ ∧
      HasDerivAt (moment q c (j+1) σ) d p := by
  refine ⟨_, differentiate hq hc j (fun _ => p) id continuous_const continuous_id σ, ?_⟩
  have h := differentiate hq hc (j+1) (fun x => σ*x) (fun _ => 1)
    (continuous_const.mul continuous_id) continuous_const p
  change HasDerivAt (fun y => moment q c (j+1) σ y) _ p
  simpa only [moment, id_eq, mul_one, one_mul, pow_succ', add_comm (σ * _) _] using h

/-- The zeroth moment agrees with the original whole-line integral, including
the two endpoints of the support interval. Original lines 2847–2849. -/
theorem zero_eq_line {q : Plane → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : tsupport q ⊆ {z : Plane | |z 0| ≤ c}) (σ p : ℝ) :
    moment q c 0 σ p = lineIntegral q !₂[σ,p] := by
  simp only [moment, pow_zero, mul_one, point_eq]
  change (∫ x in (-c)..c, q !₂[x,p+σ*x]) = ∫ x : ℝ, q !₂[x,p+σ*x]
  rw [intervalIntegral.integral_of_le (neg_lt_self hc).le, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hn
  have hm : (!₂[x,p+σ*x] : Plane) ∈ tsupport q :=
    subset_closure (show (!₂[x,p+σ*x] : Plane) ∈ Function.support q from hn)
  exact hx (abs_le.mp (show |x| ≤ c from hs hm))

/-- Line 2924. The inverse Fourier estimate suffices to make q uniformly
small in the vertical variable. -/
theorem small_at_infinity {q : Plane → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hdec : ∀ x y : ℝ, |q !₂[x,y]| * (1 + |y|)^2 ≤ K) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
      ∀ x y : ℝ, R ≤ |y| → |q !₂[x,y]| ≤ ε := by
  intro ε hε
  refine ⟨K/ε, by positivity, ?_⟩
  intro x y hy
  have ht : K ≤ |y| * ε := (div_le_iff₀ hε).mp hy
  have hy' : |y| ≤ (1 + |y|)^2 := by nlinarith [abs_nonneg y]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+|y|)^2)
  exact (hdec x y).trans (ht.trans
    ((mul_le_mul_of_nonneg_right hy' hε.le).trans_eq (mul_comm _ _)))

/-- Lines 2940–2941. The bound holds on both rays, with one threshold for
all slopes under consideration. Each order is fixed before this threshold. -/
theorem moment_small {q : Plane → ℝ} {c : ℝ} (hc : 0 < c)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
      ∀ x y : ℝ, R ≤ |y| → |q !₂[x,y]| ≤ ε)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ σ p : ℝ, |σ| < 1 → T ≤ |p| → |moment q c j σ p| ≤ ε := by
  let η := ε / (c^j * (2*c))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R,hR,hs⟩ := hdec η hη
  refine ⟨R+c, by positivity, ?_⟩
  intro σ p hσ hp
  have hi : ‖moment q c j σ p‖ ≤ (η*c^j) * |c - -c| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (neg_lt_self hc).le] at hx
    have hx' : |x| ≤ c := abs_le.mpr ⟨hx.1.le,hx.2⟩
    have hu : |σ*x| ≤ c := by
      rw [abs_mul]
      exact (mul_le_mul hσ.le hx' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ht : R ≤ |p+σ*x| := by
      have ha : |p| ≤ |p+σ*x| + |σ*x| := by
        have h := abs_add_le (p+σ*x) (-(σ*x))
        rwa [show p+σ*x + -(σ*x) = p by ring, abs_neg] at h
      linarith
    rw [Real.norm_eq_abs, point_eq, abs_mul, abs_pow]
    exact mul_le_mul (hs _ _ ht) (pow_le_pow_left₀ (abs_nonneg _) hx' j)
      (by positivity) hη.le
  rw [Real.norm_eq_abs, show c - -c = 2*c by ring,
    abs_of_pos (by positivity : 0 < 2*c), mul_assoc, show η*(c^j*(2*c)) = ε by
      exact div_mul_cancel₀ _ (by positivity : c^j*(2*c) ≠ 0)] at hi
  exact hi

/-- Lines 2935–2942. All moments vanish simultaneously on the two open
half-lines. This uses a first derivative at each induction step. -/
theorem vanishing {q : Plane → ℝ} {c P : ℝ} (hc : 0 < c)
    (hq : ContDiff ℝ 1 q) (hs : tsupport q ⊆ {z : Plane | |z 0| ≤ c})
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
      ∀ x y : ℝ, R ≤ |y| → |q !₂[x,y]| ≤ ε)
    (hl : ∀ σ p : ℝ, |σ| < 1 → P < |p| → lineIntegral q !₂[σ,p] = 0) :
    ∀ j : ℕ, ∀ σ p : ℝ, |σ| < 1 → P < |p| → moment q c j σ p = 0 := by
  intro j
  induction j with
  | zero =>
    intro σ p hσ hp
    exact (zero_eq_line hc hs σ p).trans (hl σ p hσ hp)
  | succ j ih =>
    intro σ p hσ hp
    let f := moment q c (j+1) σ
    have hd (y : ℝ) (hy : P < |y|) : HasDerivAt f 0 y := by
      obtain ⟨d,hdσ,hdp⟩ := moment_derivatives hq hc j σ y
      have hz : HasDerivAt (fun t => moment q c j t y) 0 σ := by
        refine (hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_abs.continuousAt (x := σ)).eventually (Iio_mem_nhds hσ)] with t ht
        exact ih t y ht hy
      exact (hdσ.unique hz) ▸ hdp
    have hconst (S : Set ℝ) (ho : IsOpen S) (hpc : IsPreconnected S)
        (hS : ∀ y ∈ S, P < |y|) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) :
        f u = f v :=
      ho.is_const_of_deriv_eq_zero hpc
        (show DifferentiableOn ℝ f S from fun y hy => (hd y (hS y hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => (hd y (hS y hy)).deriv) hu hv
    change f p = 0
    by_contra hne
    have hp' : 0 < |f p| := abs_pos.mpr hne
    obtain ⟨T,hT,ht⟩ := moment_small hc hdec (j+1) (half_pos hp')
    let U := max T (P+1)
    have hU : T ≤ U := le_max_left _ _
    have hU' : P < U := lt_of_lt_of_le (by linarith : P < P+1) (le_max_right _ _)
    have hU₀ := hT.trans hU
    have hε : |f p| ≤ |f p| / 2 := by
      rcases lt_abs.mp hp with h | h
      · have heq := hconst (Ioi P) isOpen_Ioi isPreconnected_Ioi
          (fun y hy => lt_of_lt_of_le hy (le_abs_self y)) (u := p) (v := U) h hU'
        have hem := ht σ U hσ (by rwa [abs_of_nonneg hU₀])
        exact (congrArg (fun a : ℝ => |a|) heq).le.trans hem
      · have heq := hconst (Iio (-P)) isOpen_Iio isPreconnected_Iio
          (fun y hy => lt_of_lt_of_le (by change y < -P at hy; linarith : P < -y)
            (neg_le_abs y)) (u := p) (v := -U) (by change p < -P; linarith)
          (by change -U < -P; linarith)
        have hem := ht σ (-U) hσ (by rwa [abs_neg, abs_of_nonneg hU₀])
        exact (congrArg (fun a : ℝ => |a|) heq).le.trans hem
    linarith

/-- Line 2934. Three factors of absolute value at least two are incompatible
with a cubic of absolute value at most one. -/
theorem cubic_small {u v w : ℝ} (h : |cubic u v w| ≤ 1) :
    |u| < 2 ∨ |v| < 2 ∨ |w| < 2 := by
  by_contra! H
  obtain ⟨hu,hv,hw⟩ := H
  have hc : |u| * |v| * |w| ≤ 1+|u|+|v|+|w| := by
    rw [← abs_mul, ← abs_mul, show u*v*w = cubic u v w + u + v + w by unfold cubic; ring]
    have h₀ := abs_add_le (cubic u v w) u
    have h₁ := abs_add_le (cubic u v w + u) v
    have h₂ := abs_add_le (cubic u v w + u + v) w
    linarith only [h,h₀,h₁,h₂]
  have h₁ : 4*|u| ≤ |u| * |v| * |w| := by
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul hv hw (by norm_num) (abs_nonneg _)) (abs_nonneg u)]
  have h₂ : 4*|v| ≤ |u| * |v| * |w| := by
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul hu hw (by norm_num) (abs_nonneg _)) (abs_nonneg v)]
  have h₃ : 4*|w| ≤ |u| * |v| * |w| := by
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul hu hv (by norm_num) (abs_nonneg _)) (abs_nonneg w)]
  linarith

/-- The vertical cutoff is fixed before choosing the slope. -/
theorem bounded_band {a b d σ p : ℝ} (hσ : |σ| < 1)
    (h : (!₂[σ,p] : Plane) ∈ band a b d) :
    |p| ≤ 2 + |a| + |b| + |d| := by
  have hv (u : ℝ) (hu : |p+u*σ| < 2) : |p| ≤ 2 + |u| := by
    have h₁ := abs_add_le (p+u*σ) (-(u*σ))
    rw [show p+u*σ + -(u*σ) = p by ring, abs_neg, abs_mul] at h₁
    nlinarith [mul_le_mul_of_nonneg_left hσ.le (abs_nonneg u)]
  change |cubic (p+a*σ) (p+b*σ) (p+d*σ)| ≤ 1 at h
  rcases cubic_small h with h | h | h
  · linarith [hv a h, abs_nonneg b, abs_nonneg d]
  · linarith [hv b h, abs_nonneg a, abs_nonneg d]
  · linarith [hv d h, abs_nonneg a, abs_nonneg b]

/-- Lemma B.1, lines 2913–2942. Remove the all-orders moment hypothesis
from area_from_slices. The finite-area construction and Fourier inversion
are still to supply the actual functions, bounds and line identity. -/
theorem area_from_decay {q : Plane → ℝ} {G : Plane → ℂ} {c K : ℝ} {r D : ℕ}
    (hc : 0 < c) (hr : 6 ≤ r) (hq : ContDiff ℝ r q)
    (hs : tsupport q ⊆ {z : Plane | |z 0| ≤ c}) (hK : 0 ≤ K)
    (hdec : ∀ x y : ℝ, |q !₂[x,y]| * (1 + |y|)^2 ≤ K)
    (hline : ∀ s : Plane, lineIntegral q s = (G s).im)
    (hnz : ∃ s, (G s).im ≠ 0)
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h₁ : a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ ≠ c₁) (h₂ : a₂ ≠ b₂ ∧ a₂ ≠ c₂ ∧ b₂ ≠ c₂)
    (hvanish : ∀ s ∉ band a₁ b₁ c₁ ∪ band a₂ b₂ c₂, (G s).im = 0)
    (hhalf : ∀ ξ ∈ tsupport (hat G), ∀ v : ℝ, |v| < 1/c → 0 ≤ v * ξ 0 + ξ 1)
    (hG : ContDiff ℝ D G) (hg : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ D, ∀ z : Plane,
      ‖iteratedFDeriv ℝ i G z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹) :
    AreaWitness c r D q G := by
  let P := max (2+|a₁|+|b₁|+|c₁|) (2+|a₂|+|b₂|+|c₂|)
  have hl (σ p : ℝ) (hσ : |σ| < 1) (hp : P < |p|) : lineIntegral q !₂[σ,p] = 0 := by
    rw [hline]
    apply hvanish
    rintro (h | h)
    · exact (not_lt_of_ge ((bounded_band hσ h).trans (le_max_left _ _))) hp
    · exact (not_lt_of_ge ((bounded_band hσ h).trans (le_max_right _ _))) hp
  have hq' : ContDiff ℝ 1 q := hq.of_le (by exact_mod_cast (show 1 ≤ r by omega))
  have hv := vanishing hc hq' hs (small_at_infinity hK hdec) hl
  refine area_from_slices (P := P) hc hq hs ?_ ?_ hline hnz h₁ h₂ hvanish hhalf hG hg
  · intro y
    simp_rw [← point_eq]
    exact hq.continuous.comp (by unfold point; fun_prop)
  · intro y hy j
    simpa only [moment, zero_mul, add_zero, point_eq] using
      hv j 0 y (by norm_num) hy

#print axioms point_eq
#print axioms differentiate
#print axioms moment_derivatives
#print axioms zero_eq_line
#print axioms small_at_infinity
#print axioms moment_small
#print axioms vanishing
#print axioms cubic_small
#print axioms bounded_band
#print axioms area_from_decay
end Helmholtz.Concentration.Moments
end
