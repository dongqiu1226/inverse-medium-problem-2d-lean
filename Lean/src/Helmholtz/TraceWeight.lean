import Mathlib

/-!
Appendix A, lines 2671–2680. The scalar borderline trace weight is
integrable with an explicit logarithmic loss. The proof keeps the large
frequency tail and proves integrability before passing to the whole line.
-/
noncomputable section
open Set Filter MeasureTheory FourierTransform
open scoped Topology Interval

namespace Helmholtz.TraceWeight

def weight (ε x : ℝ) : ℝ :=
  1 / ((1 + ε * |x|) ^ 4 * Real.sqrt (1 + x ^ 2))

def majorant (ε x : ℝ) : ℝ := 4 * (1 / (1 + x) - ε / (1 + ε * x))
def potential (ε x : ℝ) : ℝ := 4 * (Real.log (1 + x) - Real.log (1 + ε*x))

theorem weight_pos {ε : ℝ} (he : 0 < ε) (x : ℝ) : 0 < weight ε x := by
  unfold weight
  positivity

theorem weight_cont {ε : ℝ} (he : 0 < ε) : Continuous (weight ε) := by
  unfold weight
  refine continuous_const.div (by fun_prop) ?_
  intro x
  positivity

theorem majorant_bound {ε x : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) (hx : 0 ≤ x) :
    weight ε x ≤ majorant ε x := by
  let t := 1 + ε*x
  let r := Real.sqrt (1 + x ^ 2)
  have h1 : 1 ≤ t := le_add_of_nonneg_right (mul_nonneg he.le hx)
  have ht : 0 < t := zero_lt_one.trans_le h1
  have hr : 0 < r := by unfold r; positivity
  have hs : r ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have ha : 1 ≤ r := by nlinarith [sq_nonneg x]
  have hb : x ≤ r := by nlinarith
  have htr : 1 ≤ t ^ 3 := one_le_pow₀ h1
  have h4 : t ≤ t ^ 4 := by nlinarith only [mul_le_mul_of_nonneg_right htr ht.le]
  have h2 : (1+x)*t ≤ 4*(1-ε)*(t^4*r) := by
    calc
      _ ≤ (2*r)*t := mul_le_mul_of_nonneg_right (by linarith) ht.le
      _ = 2 * (t*r) := by ring
      _ ≤ 4*(1-ε)*(t^4*r) := mul_le_mul (by linarith)
        (mul_le_mul_of_nonneg_right h4 hr.le) (by positivity) (by linarith)
  have hm : majorant ε x = (4*(1-ε)) / ((1+x)*t) := by
    dsimp [majorant, t]
    field_simp
    <;> ring
  rw [hm, weight, abs_of_nonneg hx]
  exact (div_le_div_iff₀ (show 0 < t^4*r by positivity)
    (show 0 < (1+x)*t by positivity)).mpr (by simpa only [one_mul] using h2)

theorem differentiate {ε x : ℝ} (he : 0 < ε) (hx : 0 ≤ x) :
    HasDerivAt (potential ε) (majorant ε x) x := by
  have h₁ : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
    (hasDerivAt_id x).const_add 1
  have h₂ : HasDerivAt (fun y : ℝ => 1 + ε*y) ε x := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id x).const_mul ε).const_add 1
  have hl := h₁.log (by change (1+x : ℝ) ≠ 0; positivity)
  have hr := h₂.log (by change (1+ε*x : ℝ) ≠ 0; positivity)
  exact (hl.sub hr).const_mul 4

theorem truncated {ε R : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) (hR : 0 ≤ R) :
    (∫ x in (0 : ℝ)..R, weight ε x) ≤ 4 * Real.log (1 / ε) := by
  have hc : ContinuousOn (majorant ε) (Icc 0 R) := by
    unfold majorant
    refine continuousOn_const.mul (ContinuousOn.sub
      (continuousOn_const.div (by fun_prop) ?_)
      (continuousOn_const.div (by fun_prop) ?_))
    · intro x hx
      have hx' : 0 ≤ x := hx.1
      positivity
    · intro x hx
      have hx' : 0 ≤ x := hx.1
      positivity
  have hi : IntervalIntegrable (majorant ε) volume 0 R :=
    hc.intervalIntegrable_of_Icc hR
  have hf : (∫ x in (0 : ℝ)..R, majorant ε x) = potential ε R - potential ε 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    intro x hx
    rw [uIcc_of_le hR] at hx
    exact differentiate he hx.1
  have hq : (1+R)/(1+ε*R) ≤ 1/ε := by
    rw [div_le_div_iff₀ (by positivity) he]
    linarith
  have hl := Real.log_le_log (show 0 < (1+R)/(1+ε*R) by positivity) hq
  rw [Real.log_div (by positivity) (by positivity)] at hl
  refine (intervalIntegral.integral_mono_on hR ((weight_cont he).intervalIntegrable _ _) hi
    (fun _ hx => majorant_bound he he' hx.1)).trans ?_
  rw [hf, show potential ε 0 = 0 by simp [potential] ]
  dsimp [potential]
  linarith

theorem symmetric {ε R : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) (hR : 0 ≤ R) :
    (∫ x in -R..R, weight ε x) ≤ 8 * Real.log (1 / ε) := by
  have hc := weight_cont he
  have reflect : (∫ x in (0 : ℝ)..R, weight ε x) = ∫ x in -R..0, weight ε x := by
    have eq := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := R) (weight ε)
    simpa only [weight, abs_neg, neg_sq, neg_zero] using eq
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R), ← reflect]
  linarith only [truncated he he' hR]

/-- The Fourier weight in the Cauchy–Schwarz step on the whole line. -/
theorem logarithmic {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    Integrable (weight ε) ∧ (∫ x : ℝ, weight ε x) ≤ 8 * Real.log (1 / ε) := by
  have hb : Tendsto (fun R : ℝ => R) atTop atTop := tendsto_id
  have ha : Tendsto (fun R : ℝ => -R) atTop atBot := tendsto_neg_atTop_atBot
  have hbound : ∀ᶠ R : ℝ in atTop, (∫ x in -R..R, weight ε x) ≤
      8 * Real.log (1 / ε) :=
    (eventually_ge_atTop 0).mono (fun _ h => symmetric he he' h)
  have hi : Integrable (weight ε) := by
    refine integrable_of_intervalIntegral_norm_bounded (8 * Real.log (1 / ε))
      (fun R => (weight_cont he).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ha hb ?_
    have hw : ∀ x, ‖weight ε x‖ = weight ε x :=
      fun x => (Real.norm_eq_abs _).trans (abs_of_pos (weight_pos he x))
    simpa only [hw] using hbound
  exact ⟨hi, le_of_tendsto (intervalIntegral_tendsto_integral hi ha hb) hbound⟩

/-- Weighted Cauchy–Schwarz. The exact relation g² = H·weight also
proves integrability of g, before a Bochner integral is used. -/
theorem weighted_cauchy {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2)
    {g H : ℝ → ℝ} (hg : Measurable g) (hg₀ : ∀ η, 0 ≤ g η)
    (hi : Integrable H) (hs : ∀ η, g η ^ 2 = H η * weight ε η) :
    Integrable g ∧ (∫ η, g η) ^ 2 ≤ (8 * Real.log (1 / ε)) * ∫ η, H η := by
  obtain ⟨hw, hm⟩ := logarithmic he he'
  have young (a t η : ℝ) :
      (2*a*t)*g η ≤ a^2*H η + t^2*weight ε η := by
    apply le_of_mul_le_mul_right _ (weight_pos he η)
    have h := sq_nonneg (a*g η - t*weight ε η)
    have h' := congrArg (fun z : ℝ => a^2 * z) (hs η)
    change a^2 * g η ^ 2 = a^2 * (H η * weight ε η) at h'
    nlinarith only [h, h']
  have hg' : Integrable g := by
    refine (hi.add hw).mono_nonneg hg.aestronglyMeasurable (ae_of_all _ hg₀) ?_
    filter_upwards with η
    change g η ≤ H η + weight ε η
    linarith only [young 1 1 η, hg₀ η]
  refine ⟨hg', ?_⟩
  let a := 8 * Real.log (1 / ε)
  let t := ∫ η, g η
  have ha : 0 < a := mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ he).mpr (by linarith)))
  have ht : (∫ η, (2*a*t)*g η) ≤ ∫ η, a^2*H η + t^2*weight ε η :=
    integral_mono (hg'.const_mul _) ((hi.const_mul _).add (hw.const_mul _)) (young a t)
  rw [integral_add (hi.const_mul _) (hw.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at ht
  change 2*a*t*t ≤ _ at ht
  change (∫ η, weight ε η) ≤ a at hm
  change t^2 ≤ a * ∫ η, H η
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [ht, mul_le_mul_of_nonneg_left hm (sq_nonneg t)]

/-- Scalar frequency-slice bound at the half-derivative endpoint. -/
theorem sliced_cauchy {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2)
    {F : ℝ → ℝ} (hF : Measurable F) (hn : ∀ η, 0 ≤ F η)
    (hi : Integrable (fun η => Real.sqrt (1 + η^2) * F η ^ 2)) :
    Integrable (fun η => F η / (1 + ε*|η|)^2) ∧
    (∫ η, F η / (1 + ε*|η|)^2) ^ 2 ≤
      (8 * Real.log (1 / ε)) * ∫ η, Real.sqrt (1 + η^2) * F η ^ 2 := by
  refine weighted_cauchy he he' (by fun_prop) (fun η => div_nonneg (hn η) (sq_nonneg _))
    hi ?_
  intro η
  unfold weight
  have hs : 0 < Real.sqrt (1 + η^2) := by positivity
  field_simp
  <;> ring

abbrev Slice := Lp (α := ℝ) ℂ 2

/-- Appendix A, lines 2670–2680. A graph enters only through a phase of
unit modulus. Here v is the mollified partial inverse Fourier transform,
G its graph modulation, and V the original Fourier slices. Measurability,
the multiplier estimate and identification of the trace with this integral
must be justified for a given mollifier and Sobolev representative. -/
theorem graph_trace {ε C : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) (_hc : 0 ≤ C)
    (φ : ℝ → ℝ) (G v V : ℝ → Slice)
    (hg : AEStronglyMeasurable G volume) (hv : Measurable (fun η => ‖V η‖))
    (hi : Integrable (fun η => Real.sqrt (1 + η^2) * ‖V η‖ ^ 2))
    (hphase : ∀ᵐ η : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume,
      G η x = Complex.exp (((η * φ x : ℝ) : ℂ) * Complex.I) * v η x)
    (hmul : ∀ᵐ η : ℝ ∂volume, ∀ᵐ ξ : ℝ ∂volume,
      ‖(𝓕 (v η)) ξ‖ ≤ (C / (1 + ε*|η|)^2) * ‖V η ξ‖) :
    Integrable G ∧ ‖∫ η, G η‖ ^ 2 ≤ C^2 * ((8 * Real.log (1 / ε)) *
      ∫ η, Real.sqrt (1 + η^2) * ‖V η‖ ^ 2) := by
  obtain ⟨hF, hcs⟩ := sliced_cauchy he he' hv (fun η => norm_nonneg _) hi
  have hh : ∀ᵐ η : ℝ ∂volume, ‖G η‖ ≤ C * (‖V η‖ / (1 + ε*|η|)^2) := by
    filter_upwards [hphase, hmul] with η hp hm
    have h : ‖G η‖ ≤ ‖v η‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hp] with x hx
      simp [hx, norm_mul, Complex.norm_exp]
    rw [← Lp.norm_fourier_eq (v η)] at h
    have hn := Lp.norm_le_mul_norm_of_ae_le_mul hm
    refine h.trans (hn.trans ?_)
    exact le_of_eq (by ring)
  refine ⟨(hF.const_mul C).mono' hg hh, ?_⟩
  have h := norm_integral_le_of_norm_le (hF.const_mul C) hh
  rw [integral_const_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hcs (sq_nonneg C)

#print axioms weight_pos
#print axioms weight_cont
#print axioms majorant_bound
#print axioms differentiate
#print axioms truncated
#print axioms symmetric
#print axioms logarithmic
#print axioms weighted_cauchy
#print axioms sliced_cauchy
#print axioms graph_trace

end Helmholtz.TraceWeight
end
