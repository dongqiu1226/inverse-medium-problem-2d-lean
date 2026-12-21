import MorseAverage

/-!
Lemma 5.6. Classification C. One-dimensional Morse chart at the
translated critical point 0. The phase and its two actual derivatives
are tied by HasDerivAt. The estimates depend only on curvature bounds.
-/
noncomputable section
namespace Helmholtz.Simple.FiniteMorse
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

def triangular (t : ℝ) := 2*(1-t)
def Q (h : ℝ → ℝ) := avg triangular h
def mean (h : ℝ → ℝ) := avg (fun _ => 1) h
def chart (h : ℝ → ℝ) (x : ℝ) := x * Real.sqrt (Q h x)

def normalized (w : ℝ → ℝ) : Prop :=
  Continuous w ∧ (∀ t ∈ unitSeg, 0 ≤ w t) ∧ (∫ t in (0:ℝ)..1, w t) = 1

theorem norm_linear : normalized (fun _ => 1) :=
  ⟨continuous_const,fun _ _ => zero_le_one,by simp⟩

theorem norm_triangular : normalized triangular := by
  refine ⟨by unfold triangular; fun_prop,?_,?_⟩
  · intro t ht
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)
  · have ha : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
    have hb : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
      continuous_id.intervalIntegrable _ _
    unfold triangular
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ha hb,integral_id]
    norm_num

theorem avg_zero {w : ℝ → ℝ} (hw : normalized w) (h : ℝ → ℝ) :
    avg w h 0 = h 0 := by
  rw [avg_interval]
  simp only [mul_zero,intervalIntegral.integral_mul_const,hw.2.2,one_mul]

theorem avg_range {R a b x : ℝ} {w h : ℝ → ℝ} (hw : normalized w)
    (hc : ContinuousOn h (zone R))
    (hb : ∀ y ∈ zone R, a ≤ h y ∧ h y ≤ b) (hx : x ∈ zone R) :
    a ≤ avg w h x ∧ avg w h x ≤ b := by
  have hi : IntervalIntegrable (fun t => w t * h (t*x)) volume (0:ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (avg_integrable hw.1 hc hx)
  rw [avg_interval]
  constructor
  · calc
      a = ∫ t in (0:ℝ)..1, w t * a := by rw [intervalIntegral.integral_mul_const,hw.2.2,one_mul]
      _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one
        ((hw.1.mul continuous_const).intervalIntegrable _ _) hi
        (fun t ht => mul_le_mul_of_nonneg_left (hb _ (inside hx ht)).1 (hw.2.1 t ht))
  · calc
      _ ≤ ∫ t in (0:ℝ)..1, w t * b := intervalIntegral.integral_mono_on zero_le_one hi
        ((hw.1.mul continuous_const).intervalIntegrable _ _)
        (fun t ht => mul_le_mul_of_nonneg_left (hb _ (inside hx ht)).2 (hw.2.1 t ht))
      _ = b := by rw [intervalIntegral.integral_mul_const,hw.2.2,one_mul]

theorem segment_ftc {R : ℝ} {f h w : ℝ → ℝ} (hw : Continuous w)
    (hc : ContinuousOn h (zone R)) {x : ℝ} (hx : x ∈ zone R) (A : ℝ)
    (hd : ∀ t ∈ unitSeg, HasDerivAt f (A * (w t * h (t*x))) t) :
    f 1 - f 0 = A * avg w h x := by
  have hi : IntervalIntegrable (fun t => w t * h (t*x)) volume (0:ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (avg_integrable hw hc hx)
  rw [avg_interval,← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hi.const_mul A)).symm
  intro t ht
  exact hd _ (by simpa only [uIcc_of_le zero_le_one] using ht)

theorem first_difference {R x : ℝ} {g h : ℝ → ℝ} (h₀ : g 0 = 0)
    (hg : ∀ y ∈ zone R, HasDerivAt g (h y) y)
    (hc : ContinuousOn h (zone R)) (hx : x ∈ zone R) :
    g x = x * mean h x := by
  have ht := segment_ftc (f := fun t => g (t*x)) norm_linear.1 hc hx x (by
    intro t hu
    have hd := (hg _ (inside hx hu)).comp t ((hasDerivAt_id' t).mul_const x)
    simpa [Function.comp_def,mul_comm] using hd)
  simpa [mean,h₀] using ht

/-- The first-order term in the derivative of the auxiliary path
cancels before integration. The chart is well-defined at x=0. -/
theorem second_difference {R x : ℝ} {f g h : ℝ → ℝ} (h₀ : g 0 = 0)
    (hf : ∀ y ∈ zone R, HasDerivAt f (g y) y)
    (hg : ∀ y ∈ zone R, HasDerivAt g (h y) y)
    (hc : ContinuousOn h (zone R)) (hx : x ∈ zone R) :
    2 * (f x - f 0) = x^2 * Q h x := by
  let H := fun t : ℝ => 2 * (f (t*x) + (1-t)*x*g (t*x))
  have hd (t : ℝ) (ht : t ∈ unitSeg) :
      HasDerivAt H (x^2 * (triangular t * h (t*x))) t := by
    have htx := inside hx ht
    have hu : HasDerivAt (fun s : ℝ => s*x) x t := by
      simpa using (hasDerivAt_id' t).mul_const x
    have hF := (hf _ htx).comp t hu
    have hG := (hg _ htx).comp t hu
    have hb := (((hasDerivAt_id' t).const_sub 1).mul_const x).mul hG
    have ha := (hF.add hb).const_mul 2
    unfold H
    convert ha using 1 <;> try rfl
    simp only [triangular, Function.comp_apply]
    ring
  have he := segment_ftc norm_triangular.1 hc hx (x^2) hd
  simp [H,h₀] at he
  unfold Q
  linarith

theorem chart_regular {R a b : ℝ} {r : ℕ} {h : ℝ → ℝ}
    (ha : 0 < a) (hc : ContDiffOn ℝ r h (zone R))
    (hb : ∀ y ∈ zone R, a ≤ h y ∧ h y ≤ b) :
    ContDiffOn ℝ r (chart h) (zone R) := by
  have hq : ContDiffOn ℝ r (Q h) (zone R) := avg_regular r norm_triangular.1 hc
  have hp : ∀ x ∈ zone R, Q h x ≠ 0 := fun x hx =>
    (ha.trans_le (avg_range norm_triangular hc.continuousOn hb hx).1).ne'
  exact contDiffOn_id.mul (hq.sqrt hp)

theorem normal_form {R a b : ℝ} {f g h : ℝ → ℝ} (h₀ : g 0 = 0)
    (hf : ∀ y ∈ zone R, HasDerivAt f (g y) y)
    (hg : ∀ y ∈ zone R, HasDerivAt g (h y) y)
    (ha : 0 < a) (hc : ContinuousOn h (zone R))
    (hb : ∀ y ∈ zone R, a ≤ h y ∧ h y ≤ b) :
    ∀ x ∈ zone R, f x = f 0 + (chart h x)^2 / 2 := by
  intro x hx
  have hp : 0 < Q h x := ha.trans_le (avg_range norm_triangular hc hb hx).1
  rw [chart,mul_pow,Real.sq_sqrt hp.le]
  linarith [second_difference h₀ hf hg hc hx]

/-- At the center use the slope limit instead of dividing by the
vanishing chart. Away from it, differentiate the square identity. -/
theorem chart_diff {R a b : ℝ} {f g h : ℝ → ℝ} (h₀ : g 0 = 0)
    (hf : ∀ y ∈ zone R, HasDerivAt f (g y) y)
    (hg : ∀ y ∈ zone R, HasDerivAt g (h y) y)
    (ha : 0 < a) (hC : ContinuousOn h (zone R))
    (hb : ∀ y ∈ zone R, a ≤ h y ∧ h y ≤ b)
    {x : ℝ} (hx : x ∈ zone R) :
    HasDerivAt (chart h) (mean h x / Real.sqrt (Q h x)) x := by
  have hp : 0 < Q h x := ha.trans_le (avg_range norm_triangular hC hb hx).1
  by_cases hzero : x = 0
  · subst x
    have h₁ : mean h 0 / Real.sqrt (Q h 0) = Real.sqrt (Q h 0) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hp).ne',← pow_two,Real.sq_sqrt hp.le]
      exact (avg_zero norm_linear h).trans (avg_zero norm_triangular h).symm
    have hq : ContinuousAt (Q h) 0 :=
      (avg_cont norm_triangular.1 hC).continuousAt (isOpen_Ioo.mem_nhds hx)
    rw [h₁,hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun y => Real.sqrt (Q h y)) (𝓝[≠] (0:ℝ)) (𝓝 (Real.sqrt (Q h 0))) :=
      (Real.continuous_sqrt.continuousAt.comp hq).tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    rw [slope_def_field,chart,chart,zero_mul,sub_zero,sub_zero,mul_div_cancel_left₀ _ hy']
  have hq : DifferentiableAt ℝ (Q h) x := by
    have hd : DifferentiableAt ℝ (fun t => 2 * (f t - f 0) / t^2) x :=
      ((differentiableAt_const _).mul ((hf x hx).differentiableAt.sub_const _)).div
        (differentiableAt_id.pow 2) (pow_ne_zero 2 hzero)
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx, isClosed_singleton.isOpen_compl.mem_nhds
      (show x ∈ ({0}:Set ℝ)ᶜ from hzero)] with t ht ht'
    rw [second_difference h₀ hf hg hC ht,mul_div_cancel_left₀ _ (pow_ne_zero 2 ht')]
  have hy : DifferentiableAt ℝ (chart h) x :=
    differentiableAt_id.mul (hq.sqrt hp.ne')
  have hn : (fun t => (chart h t)^2) =ᶠ[𝓝 x] (fun t => 2*(f t - f 0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    linarith [normal_form h₀ hf hg ha hC hb t ht]
  have hl := (((hf x hx).sub_const (f 0)).const_mul 2).congr_of_eventuallyEq hn
  have he := (hy.hasDerivAt.pow 2).unique hl
  have heq : deriv (chart h) x = mean h x / Real.sqrt (Q h x) := by
    rw [eq_div_iff (Real.sqrt_pos.mpr hp).ne']
    apply mul_left_cancel₀ hzero
    rw [first_difference h₀ hg hC hx] at he
    norm_num at he
    rw [show chart h x = x * Real.sqrt (Q h x) from rfl] at he
    nlinarith only [he]
  rw [← heq]
  exact hy.hasDerivAt

theorem chart_bounds {R a b : ℝ} {f g h : ℝ → ℝ} (h₀ : g 0 = 0)
    (hf : ∀ y ∈ zone R, HasDerivAt f (g y) y)
    (hg : ∀ y ∈ zone R, HasDerivAt g (h y) y)
    (ha : 0 < a) (hc : ContinuousOn h (zone R))
    (hb : ∀ y ∈ zone R, a ≤ h y ∧ h y ≤ b) {x : ℝ} (hx : x ∈ zone R) :
    a / Real.sqrt b ≤ deriv (chart h) x ∧ deriv (chart h) x ≤ b / Real.sqrt a := by
  have hm : a ≤ mean h x ∧ mean h x ≤ b := avg_range norm_linear hc hb hx
  have hq : a ≤ Q h x ∧ Q h x ≤ b := avg_range norm_triangular hc hb hx
  have hp := Real.sqrt_pos.mpr (ha.trans_le hq.1)
  rw [(chart_diff h₀ hf hg ha hc hb hx).deriv]
  constructor
  · exact (div_le_div_of_nonneg_left ha.le hp (Real.sqrt_le_sqrt hq.2)).trans
      (div_le_div_of_nonneg_right hm.1 hp.le)
  · exact (div_le_div_of_nonneg_right hm.2 hp.le).trans
      (div_le_div_of_nonneg_left (ha.le.trans (hm.1.trans hm.2)) (Real.sqrt_pos.mpr ha)
        (Real.sqrt_le_sqrt hq.1))

/-- Both Lipschitz constants are independent of the critical point,
family index, and the size of the interval of validity. -/
theorem chart_secant {R a b : ℝ} {f g h : ℝ → ℝ} (h₀ : g 0 = 0)
    (hf : ∀ y ∈ zone R, HasDerivAt f (g y) y)
    (hg : ∀ y ∈ zone R, HasDerivAt g (h y) y)
    (ha : 0 < a) (hc : ContinuousOn h (zone R))
    (hb : ∀ y ∈ zone R, a ≤ h y ∧ h y ≤ b)
    {x y : ℝ} (hx : x ∈ zone R) (hy : y ∈ zone R) (hxy : x < y) :
    a/Real.sqrt b * (y-x) ≤ chart h y - chart h x ∧
    chart h y - chart h x ≤ b/Real.sqrt a * (y-x) := by
  have hi (z : ℝ) (hz : z ∈ Icc x y) : z ∈ zone R :=
    ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩
  have hd (z : ℝ) (hz : z ∈ Icc x y) := chart_diff h₀ hf hg ha hc hb (hi z hz)
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (chart h) hxy
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
  have hh : deriv (chart h) z = (chart h y - chart h x)/(y-x) := by
    simpa only [slope_def_field] using he
  have ht := chart_bounds h₀ hf hg ha hc hb (hi z (Ioo_subset_Icc_self hz))
  rwa [hh,le_div_iff₀ (sub_pos.mpr hxy),div_le_iff₀ (sub_pos.mpr hxy)] at ht

/-- The image contains a common window even if the phase is defined
only on the open interval. There is exactly one preimage in that interval. -/
theorem chart_window {R a b : ℝ} {f g h : ℝ → ℝ} (h₀ : g 0 = 0)
    (hf : ∀ y ∈ zone R, HasDerivAt f (g y) y)
    (hg : ∀ y ∈ zone R, HasDerivAt g (h y) y)
    (ha : 0 < a) (hc : ContinuousOn h (zone R))
    (hb : ∀ y ∈ zone R, a ≤ h y ∧ h y ≤ b)
    {w : ℝ} (hw : |w| < R * Real.sqrt a) :
    ∃! x : ℝ, x ∈ zone R ∧ chart h x = w := by
  have hp := Real.sqrt_pos.mpr ha
  obtain ⟨s,hs,hsR⟩ := exists_between ((div_lt_iff₀ hp).mpr hw)
  have hs₀ : 0 < s := (div_nonneg (abs_nonneg _) hp.le).trans_lt hs
  have hs' := (div_lt_iff₀ hp).mp hs
  have hi : Icc (-s) s ⊆ zone R := fun t ht =>
    ⟨(neg_lt_neg hsR).trans_le ht.1,ht.2.trans_lt hsR⟩
  have hss : -s ≤ s := by linarith
  have hl : chart h (-s) ≤ w := by
    have ht : a ≤ Q h (-s) := (avg_range norm_triangular hc hb (hi (left_mem_Icc.mpr hss))).1
    rw [chart,neg_mul]
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hs₀.le,neg_le_abs w]
  have hr : w ≤ chart h s := by
    have ht : a ≤ Q h s := (avg_range norm_triangular hc hb (hi (right_mem_Icc.mpr hss))).1
    rw [chart]
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hs₀.le,le_abs_self w]
  have hcont : ContinuousOn (chart h) (Icc (-s) s) := fun t ht =>
    (chart_diff h₀ hf hg ha hc hb (hi ht)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hss hcont (show w ∈ Icc _ _ from ⟨hl,hr⟩)
  have hb' : 0 < b := ha.trans_le ((hb x (hi hx)).1.trans (hb x (hi hx)).2)
  have hsmono : StrictMonoOn (chart h) (zone R) := by
    intro y hy z hz hyz
    have ht := (chart_secant h₀ hf hg ha hc hb hy hz hyz).1
    exact sub_pos.mp ((mul_pos (div_pos ha (Real.sqrt_pos.mpr hb')) (sub_pos.mpr hyz)).trans_le ht)
  refine ⟨x,⟨hi hx,hx'⟩,?_⟩
  intro y hy
  exact hsmono.injOn hy.1 (hi hx) (hy.2.trans hx'.symm)

#print axioms norm_linear
#print axioms norm_triangular
#print axioms avg_zero
#print axioms avg_range
#print axioms segment_ftc
#print axioms first_difference
#print axioms second_difference
#print axioms chart_regular
#print axioms normal_form
#print axioms chart_diff
#print axioms chart_bounds
#print axioms chart_secant
#print axioms chart_window
end Helmholtz.Simple.FiniteMorse
end
