import SpectralAverage

/- Appendix B.1, lines 2925–2942. The horizontal weight is applied on
(-c,c] before switching the two integrals. The frequency density is L¹
by the Jacobian identity, even if a few individual slices are exceptional. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace Helmholtz.Concentration.Lines

def windowPower (c : ℝ) (j : ℕ) (x : ℝ) :=
  (Ioc (-c) c).indicator (fun t => (t:ℂ)^j) x

def weightedSlice (F : Plane → ℂ) (c : ℝ) (j : ℕ) (s : Plane) (z : ℝ × ℝ) :=
  windowPower c j z.1 * ((2*Real.pi : ℝ):ℂ)⁻¹ * pull (kernel F s) z

theorem slice_L1 {F : Plane → ℂ} (hc : Continuous (hat F))
    (hi : Integrable (hat F) volume) (s : Plane) :
    Integrable (pull (kernel F s)) pairMeasure := by
  have hcomp : Continuous (shear 0) := by
    have he : shear 0 = fun z : ℝ × ℝ => Moments.point z.1 z.2 := by
      funext z
      simp [shear,Moments.point_eq]
    rw [he]
    unfold Moments.point
    fun_prop
  have hf : Continuous (kernel F s) := by
    unfold kernel modulated wave
    fun_prop
  exact pull_integrable hf ((preserve 0).integrable_comp_of_integrable
    (modulated_integrable hi (-s)))

theorem weighted_L1 {F : Plane → ℂ} (hF : Continuous (hat F))
    (hi : Integrable (hat F) volume) {c : ℝ} (hc : 0 < c) (j : ℕ) (s : Plane) :
    Integrable (weightedSlice F c j s) pairMeasure := by
  let N := ((2*Real.pi : ℝ):ℂ)⁻¹
  have hw : Measurable (fun z : ℝ × ℝ => windowPower c j z.1 * N) := by
    have h : Measurable (windowPower c j) :=
      (show Continuous (fun x : ℝ => (x:ℂ)^j) by fun_prop).measurable.indicator
        measurableSet_Ioc
    exact (h.comp measurable_fst).mul measurable_const
  have hb (x : ℝ) : ‖windowPower c j x‖ ≤ c^j := by
    by_cases hx : x ∈ Ioc (-c) c
    · rw [windowPower,indicator_of_mem hx,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hx.1.le,hx.2⟩) j
    · rw [windowPower,indicator_of_notMem hx,norm_zero]
      positivity
  have ha := slice_L1 hF hi s
  refine (ha.norm.const_mul (c^j*‖N‖)).mono'
    (hw.aestronglyMeasurable.mul ha.aestronglyMeasurable) ?_
  filter_upwards with z
  unfold weightedSlice
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb z.1)
    (norm_nonneg N)) (norm_nonneg _)

theorem moment_Fubini {F : Plane → ℂ} (hF : Continuous (hat F))
    (hi : Integrable (hat F) volume) {c : ℝ} (hc : 0 < c) (j : ℕ) (σ p : ℝ) :
    Moments.moment (reconstructed F) c j σ p =
      (∫ z : ℝ × ℝ, weightedSlice F c j !₂[σ,p] z ∂pairMeasure).re := by
  let s : Plane := !₂[σ,p]
  have hi' := weighted_L1 hF hi hc j s
  have hx (x : ℝ) :
      (∫ η : ℝ, weightedSlice F c j s (x,η)).re =
        (Ioc (-c) c).indicator
          (fun x => reconstructed F (Moments.point x (p+σ*x)) * x^j) x := by
    simp only [weightedSlice]
    rw [integral_const_mul]
    by_cases ht : x ∈ Ioc (-c) c
    · rw [indicator_of_mem ht,Moments.point_eq,reconstructed]
      change (windowPower c j x * ((2*Real.pi : ℝ):ℂ)⁻¹ *
        (∫ η : ℝ, pull (kernel F s) (x,η))).re =
        (inverseSlice F !₂[x,s 1+s 0*x]).re * x^j
      rw [slice_kernel,windowPower,indicator_of_mem ht,mul_assoc,
        ← Complex.ofReal_pow,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      exact mul_comm _ _
    · simp [windowPower,ht]
  rw [Moments.moment,intervalIntegral.integral_of_le (neg_le_self hc.le),
    ← integral_indicator measurableSet_Ioc,integral_prod _ hi']
  refine Eq.trans ?_ (integral_re hi'.integral_prod_left)
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hx x).symm)

theorem step_power (d t : ℝ) (k : ℕ) :
    stepPhase d t ^ k = wave (-((k:ℝ)*d*t)) := by
  induction k with
  | zero => simp [wave]
  | succ k ih =>
    rw [pow_succ,ih]
    unfold stepPhase wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem translate_slice (F : Plane → ℂ) (c : ℝ) (j : ℕ) (σ p d : ℝ) (k : ℕ)
    (x t : ℝ) :
    weightedSlice F c j !₂[σ,p+k*d] (x,t) =
      stepPhase d t ^ k * weightedSlice F c j !₂[σ,p] (x,t) := by
  have he :
      inner ℝ (shear 0 (t*x,t)) (-(!₂[σ,p+k*d] : Plane)) =
        -((k:ℝ)*d*t) + inner ℝ (shear 0 (t*x,t)) (-(!₂[σ,p] : Plane)) := by
    simp only [inner_neg_right,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
    change -((0*t+t*x)*σ+t*(p+k*d)) = -((k:ℝ)*d*t) + -((0*t+t*x)*σ+t*p)
    ring
  have hw :
      wave (inner ℝ (shear 0 (t*x,t)) (-(!₂[σ,p+k*d] : Plane))) =
        stepPhase d t ^ k * wave (inner ℝ (shear 0 (t*x,t)) (-(!₂[σ,p] : Plane))) := by
    rw [he,step_power]
    unfold wave
    rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  simp only [weightedSlice,pull,kernel,modulated,hw]
  ring

/-- Constant translated moments of the reconstructed function vanish
without an extra pointwise decay assumption on that function. -/
theorem moment_tail_zero {F : Plane → ℂ} (hF : Continuous (hat F))
    (hi : Integrable (hat F) volume) {c : ℝ} (hc : 0 < c) (j : ℕ)
    (σ p : ℝ) {d : ℝ} (hd : d ≠ 0)
    (ht : ∀ k : ℕ, Moments.moment (reconstructed F) c j σ (p+k*d) =
      Moments.moment (reconstructed F) c j σ p) :
    Moments.moment (reconstructed F) c j σ p = 0 := by
  let s : Plane := !₂[σ,p]
  let A := fun t : ℝ => ∫ x : ℝ, weightedSlice F c j s (x,t)
  have ha : Integrable A volume := (weighted_L1 hF hi hc j s).integral_prod_right
  apply spectral_zero ha hd
  intro k
  rw [← ht k,moment_Fubini hF hi hc j σ (p+k*d),
    integral_prod_symm _ (weighted_L1 hF hi hc j _)]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards with t
  unfold A
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    (translate_slice F c j σ p d k x t).symm)

theorem moments_via_translates {F : Plane → ℂ} (hF : Continuous (hat F))
    (hi : Integrable (hat F) volume) {c P : ℝ} (hc : 0 < c)
    (hq : ContDiff ℝ 1 (reconstructed F))
    (hs : tsupport (reconstructed F) ⊆ {z : Plane | |z 0| ≤ c})
    (hl : ∀ σ p : ℝ, |σ| < 1 → P < |p| → lineIntegral (reconstructed F) !₂[σ,p] = 0) :
    ∀ j : ℕ, ∀ σ p : ℝ, |σ| < 1 → P < |p| →
      Moments.moment (reconstructed F) c j σ p = 0 := by
  intro j
  induction j with
  | zero =>
    intro σ p hσ hp
    exact (Moments.zero_eq_line hc hs σ p).trans (hl σ p hσ hp)
  | succ j ih =>
    intro σ p hσ hp
    let f := Moments.moment (reconstructed F) c (j+1) σ
    have hd (y : ℝ) (hy : P < |y|) : HasDerivAt f 0 y := by
      obtain ⟨d,hdσ,hdp⟩ := Moments.moment_derivatives hq hc j σ y
      have hz : HasDerivAt (fun t => Moments.moment (reconstructed F) c j t y) 0 σ := by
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
    rcases lt_abs.mp hp with h | h
    · apply moment_tail_zero hF hi hc (j+1) σ p (d := 1) one_ne_zero
      intro k
      have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
      exact hconst (Ioi P) isOpen_Ioi isPreconnected_Ioi
        (fun y hy => lt_of_lt_of_le hy (le_abs_self y))
        (u := p+k*1) (v := p) (by change P < p+(k:ℝ)*1; linarith) h
    · apply moment_tail_zero hF hi hc (j+1) σ p (d := -1) (by norm_num)
      intro k
      have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
      exact hconst (Iio (-P)) isOpen_Iio isPreconnected_Iio
        (fun y hy => lt_of_lt_of_le (by change y < -P at hy; linarith : P < -y)
          (neg_le_abs y)) (u := p+k*(-1)) (v := p)
        (by change p+(k:ℝ)*(-1) < -P; linarith) (by change p < -P; linarith)

/-- Paper B.1. This route needs neither a y-decay bound for the inverse
nor the value estimate as an input. Positive spatial derivatives, Fourier
integrability and regularity of the inverse are still open. -/
theorem candidate_via_moments {c : ℝ} {r D : ℕ}
    (hc : 0 < c) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 1 ≤ i → i ≤ D → ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (Poles.candidate c (2*D)) z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹)
    (hh : Integrable (hat (imagPart (Poles.candidate c (2*D)))) volume)
    (hq : ContDiff ℝ r (reconstructed (imagPart (Poles.candidate c (2*D))))) :
    AreaWitness c r D (reconstructed (imagPart (Poles.candidate c (2*D))))
      (Poles.candidate c (2*D)) := by
  let F := imagPart (Poles.candidate c (2*D))
  have hd : 4 ≤ D := by omega
  have hs := actual_strip hc hd
  have hline := actual_line hc hd hh
  obtain ⟨hnz,hvanish⟩ := Poles.candidate_trace hc (2*D)
  let P := max (2+|-c/2|+|(0:ℝ)|+|c/2|) (2+|c/4|+|c/3|+|3*c/4|)
  have hl (σ p : ℝ) (hσ : |σ| < 1) (hp : P < |p|) :
      lineIntegral (reconstructed F) !₂[σ,p] = 0 := by
    unfold F
    rw [hline]
    apply hvanish
    rintro (h | h)
    · exact (not_lt_of_ge ((Moments.bounded_band hσ h).trans (le_max_left _ _))) hp
    · exact (not_lt_of_ge ((Moments.bounded_band hσ h).trans (le_max_right _ _))) hp
  have hq' : ContDiff ℝ 1 (reconstructed F) :=
    hq.of_le (by exact_mod_cast (show 1 ≤ r by omega))
  have hm := moments_via_translates (hat_continuous (actual_density hc hd).2) hh hc hq' hs hl
  have hdG : ContDiff ℝ D (Poles.candidate c (2*D)) :=
    (candidate_smooth c _).of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  refine area_from_slices (P := P) (a₁ := -c/2) (b₁ := 0) (c₁ := c/2)
    (a₂ := c/4) (b₂ := c/3) (c₂ := 3*c/4)
    hc hq hs ?_ ?_ (congrFun hline) hnz
    ⟨by linarith,by linarith,by linarith⟩ ⟨by linarith,by linarith,by linarith⟩
    hvanish (fun ξ hξ v hv => halfspace (candidate_integrable hc hd)
      (actual_modes hc hd v hv) ξ hξ) hdG (all_orders_of_positive hc D hg)
  · intro y
    simp_rw [← Moments.point_eq]
    exact hq.continuous.comp (by unfold Moments.point; fun_prop)
  · intro y hy j
    simpa only [Moments.moment,zero_mul,add_zero,Moments.point_eq] using
      hm j 0 y (by norm_num) hy

#print axioms slice_L1
#print axioms weighted_L1
#print axioms moment_Fubini
#print axioms step_power
#print axioms translate_slice
#print axioms moment_tail_zero
#print axioms moments_via_translates
#print axioms candidate_via_moments
end Helmholtz.Concentration.Lines
end
