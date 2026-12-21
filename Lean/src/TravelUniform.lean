import TravelLeading

/-!
Appendix B.2, lines 2991–3003. Classification C. A uniform bound on
the first-order truncation for every J ≥ 1, in particular the entire
requested remainder at J = 1. The proof uses the t derivative in the
original scaled prior. No differentiability of the infimum away from zero
is used here.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

/-- Every nontrivial chord admits the required real direction. -/
theorem chord_angle {z z' : Plane} (hne : z ≠ z') :
    ∃ θ : ℝ, ‖z'-z‖ • direction θ = z'-z := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  let v := ‖z'-z‖⁻¹ • (z'-z)
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖z'-z‖⁻¹ • (z'-z) from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd),inv_mul_cancel₀ hd.ne']
  have hs : (v 0)^2 + (v 1)^2 = 1 := by
    have h := real_inner_self_eq_norm_sq v
    rw [hv, PiLp.inner_apply, Fin.sum_univ_two] at h
    simpa [Real.inner_apply, sq] using h
  have hlo : -1 ≤ v 0 := by nlinarith [sq_nonneg (v 1)]
  have hhi : v 0 ≤ 1 := by nlinarith [sq_nonneg (v 1)]
  let t := Real.arccos (v 0)
  have hcos : Real.cos t = v 0 := Real.cos_arccos hlo hhi
  have hsin : Real.sin t = |v 1| := by
    rw [show t = Real.arccos (v 0) from rfl,Real.sin_arccos,
      show 1 - (v 0)^2 = (v 1)^2 by linarith,Real.sqrt_sq_eq_abs]
  have h : ∃ θ, direction θ = v := by
    by_cases h₁ : 0 ≤ v 1
    · refine ⟨t,?_⟩
      ext i
      fin_cases i <;> simp [direction,hcos,hsin,abs_of_nonneg h₁]
    · refine ⟨-t,?_⟩
      ext i
      fin_cases i <;> simp [direction,hcos,hsin,abs_of_neg (lt_of_not_ge h₁)]
  obtain ⟨θ,hθ⟩ := h
  exact ⟨θ,by rw [hθ]; exact smul_inv_smul₀ hd.ne' _⟩

theorem sqrt_lipschitz_at_one (x : ℝ) : |Real.sqrt x - 1| ≤ |x-1| := by
  by_cases hx : 0 ≤ x
  · have h : |x-1| = |Real.sqrt x - 1| * (Real.sqrt x + 1) := by
      calc
        _ = |(Real.sqrt x - 1) * (Real.sqrt x + 1)| := by
          congr 1
          nlinarith [Real.sq_sqrt hx]
        _ = _ := by rw [abs_mul,abs_of_pos (by positivity : 0 < Real.sqrt x + 1)]
    rw [h]
    exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx),zero_sub,abs_neg,abs_one,
      abs_of_neg (by linarith : x-1 < 0)]
    linarith

/-- The comparison uses an affine potential with slope max(1-δ,0).
No positivity condition on the metric polynomial is required here. -/
theorem distance_near_flat {μ : MetricJet} {J : ℕ} (hc : finite_metric μ J)
    {z z' : Plane} (hz : z ∈ K) (hz' : z' ∈ K) {e : Plane} (he : ‖e‖ = 1)
    (hv : ‖z'-z‖ • e = z'-z) {u δ : ℝ}
    (hδ : ∀ x ∈ K, |metricValue μ J x u - 1| ≤ δ) :
    |diskDistance μ J z z' u - ‖z'-z‖| ≤ δ * ‖z'-z‖ := by
  let a := max (1-δ) 0
  let p := fun _ : Plane => (0:ℝ)
  have hp : regular p := by
    apply regular_of_C1
    exact contDiffOn_const
  have ha : 0 ≤ a := le_max_right _ _
  have hspeed (x : Plane) (hx : x ∈ K) :
      a ≤ Real.sqrt (metricValue μ J x u) ∧ Real.sqrt (metricValue μ J x u) ≤ 1+δ := by
    obtain ⟨hl,hh⟩ := abs_le.mp ((sqrt_lipschitz_at_one _).trans (hδ x hx))
    exact ⟨max_le (by linarith) (Real.sqrt_nonneg _),by linarith⟩
  have hflux (x w : Plane) : flux p (a • e) u x w = a * inner ℝ e w := by
    simp [flux,p,real_inner_smul_left]
  have hchord : inner ℝ e (z'-z) = ‖z'-z‖ := by
    calc
      _ = inner ℝ e (‖z'-z‖ • e) := by rw [hv]
      _ = _ := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he]; ring
  have hl (x : Plane) (hx : x ∈ K) (w : Plane) :
      flux p (a • e) u x w ≤ 1 * (Real.sqrt (metricValue μ J x u) * ‖w‖) := by
    rw [hflux,one_mul]
    have hi : inner ℝ e w ≤ ‖w‖ := by
      simpa [he] using (le_abs_self _).trans (abs_real_inner_le_norm e w)
    exact (mul_le_mul_of_nonneg_left hi ha).trans
      (mul_le_mul_of_nonneg_right (hspeed x hx).1 (norm_nonneg w))
  have hu (x : Plane) (hx : x ∈ K) :
      Real.sqrt (metricValue μ J x u) * ‖z'-z‖ ≤
        flux p (a • e) u x (z'-z) + (1+δ-a)*‖z'-z‖ := by
    rw [hflux,hchord]
    nlinarith only [mul_le_mul_of_nonneg_right (hspeed x hx).2 (norm_nonneg (z'-z))]
  obtain ⟨h₀,h₁⟩ := compare_distance hz hz' hp (a • e) zero_lt_one (hc.evaluate u) hl hu
  simp only [p,sub_self,mul_zero,add_zero,div_one,real_inner_smul_left,hchord] at h₀ h₁
  exact abs_le.mpr ⟨by nlinarith only [h₀,
    mul_le_mul_of_nonneg_right (show 1-δ ≤ a from le_max_left _ _) (norm_nonneg (z'-z))],
    by nlinarith only [h₁]⟩

theorem scaled_differentiable (μ : MetricJet) (J : ℕ) (x : Plane) (h : ℝ) :
    Differentiable ℝ (fun t : ℝ => metricValue μ J x (t/h) - 1) := by
  suffices ha : Differentiable ℝ (fun t : ℝ => metricValue μ J x (t/h)) from ha.sub_const _
  induction J with
  | zero =>
    simp only [metricValue,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul]
    exact differentiable_const _
  | succ J ih =>
    have hs : Differentiable ℝ (fun t : ℝ => (t/h)^(J+1) * μ (J+1) x) := by
      simp only [div_eq_mul_inv]
      fun_prop
    simp only [metricValue,Finset.sum_range_succ] at ih ⊢
    exact ih.add hs

/-- Mean value on the original t interval, including signs of either t. -/
theorem scaled_mvt {g : ℝ → ℝ} (hg : Differentiable ℝ g) {B : ℝ}
    (hb : ∀ s : ℝ, |s| ≤ 1 → |deriv g s| ≤ B) {t : ℝ} (ht : |t| ≤ 1) :
    |g t - g 0| ≤ B*|t| := by
  have hseg (a b : ℝ) (ha : -1 ≤ a) (h : a < b) (h₁ : b ≤ 1) :
      |g b - g a| ≤ B * |b-a| := by
    obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope g h
      hg.continuous.continuousOn hg.differentiableOn
    have hh : deriv g s = (g b - g a)/(b-a) := by simpa only [slope_def_field] using he
    have hm := hb s (abs_le.mpr ⟨ha.trans hs.1.le,hs.2.le.trans h₁⟩)
    rwa [hh,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h.ne'))] at hm
  rcases lt_trichotomy t 0 with h|h|h
  · simpa only [abs_sub_comm (g 0),zero_sub,abs_neg] using
      hseg t 0 (abs_le.mp ht).1 h zero_le_one
  · simp [h]
  · simpa only [sub_zero] using hseg 0 t (by norm_num) h (abs_le.mp ht).2

theorem scaled_to_metric {μ : MetricJet} {J : ℕ} {x : Plane} {h C m : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1) (h₀ : μ 0 x = 1)
    (hb : ∀ t : ℝ, |t| ≤ 1 →
      |deriv (fun s : ℝ => metricValue μ J x (s/h) - 1) t| ≤ C * h^(m-1))
    {u : ℝ} (hu : |u| ≤ 1) :
    |metricValue μ J x u - 1| ≤ C * h^m * |u| := by
  have ht : |h*u| ≤ 1 := by
    rw [abs_mul,abs_of_pos hh]
    exact (mul_le_of_le_one_right hh.le hu).trans hh'
  have hm : metricValue μ J x 0 = 1 := by
    unfold metricValue
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [h₀]
    · intro j _ hj
      simp [zero_pow hj]
  have hv := scaled_mvt (scaled_differentiable μ J x h) hb ht
  have hs : h^(m-1) * h = h^m := by
    calc
      _ = h^(m-1) * h^(1:ℝ) := by rw [Real.rpow_one]
      _ = h^m := by rw [← Real.rpow_add hh,sub_add_cancel]
  simp only [mul_div_cancel_left₀ _ hh.ne',zero_div,hm,sub_self,sub_zero,
    abs_mul,abs_of_pos hh] at hv
  calc
    _ ≤ C*h^(m-1)*(h*|u|) := hv
    _ = C*(h^(m-1)*h)*|u| := by ring
    _ = _ := by rw [hs]

/-- Crucially a genuine derivative is required. No use is made of the
value assigned by deriv at a nondifferentiable argument. -/
theorem derivative_bound {f : ℝ → ℝ} {b L : ℝ} (hd : HasDerivAt f b 0)
    (hl : ∀ u : ℝ, |u| ≤ 1 → |f u - f 0| ≤ L * |u|) : |b| ≤ L := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).abs
  refine le_of_tendsto ht ?_
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
  have hu : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), |t| < 1 :=
    (continuous_id.abs.tendsto (0:ℝ)).eventually (Iio_mem_nhds (by simp))
  filter_upwards [hn,hu.filter_mono nhdsWithin_le_nhds] with u hu' h
  rw [slope_def_field,sub_zero,abs_div,div_le_iff₀ (abs_pos.mpr hu')]
  exact hl u h.le

theorem first_tail {f : ℝ → ℝ} {b L : ℝ} (hd : HasDerivAt f b 0)
    (hl : ∀ u : ℝ, |u| ≤ 1 → |f u - f 0| ≤ L * |u|) :
    |f 1 - ∑ j ∈ Finset.range (1+1), distanceCoeff f j| ≤ 2*L := by
  have h₀ : distanceCoeff f 0 = f 0 := by simp [distanceCoeff]
  have h₁ : distanceCoeff f 1 = b := by simp [distanceCoeff,hd.deriv]
  have h₂ : |f 1 - f 0| ≤ L := by simpa using hl 1 (by norm_num)
  have h₃ := derivative_bound hd hl
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,h₀,h₁]
  rw [← sub_sub]
  calc
    _ ≤ |f 1 - f 0| + |b| := by simpa only [Real.norm_eq_abs] using norm_sub_le (f 1 - f 0) b
    _ ≤ 2*L := by linarith

/-- The coefficient C and upper threshold are selected before the two
endpoints. The extra factor h is obtained by integrating the prior on
the t interval [0,h*u]. No positive lower bound on chord length is used. -/
theorem travel_first_tail {J : ℕ} {m : ℝ} {μ : ℝ → MetricJet} {Φ : ℝ → PhaseJet}
    (hin : TravelInput J m μ Φ) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀,
      ∀ z ∈ K, ∀ z' ∈ K, z ≠ z' →
        let d := diskDistance (μ h) J z z'
        |d 1 - ∑ j ∈ Finset.range (1+1), distanceCoeff d j| ≤ C*h^m := by
  obtain ⟨hJ,_,C,h₀,hC,h₀',hall⟩ := hin
  refine ⟨2*C,min h₀ 1,by positivity,lt_min h₀' zero_lt_one,?_⟩
  intro h hh z hz z' hz' hne
  have hh₀ : 0 < h := hh.1
  have hh₁ : h ≤ 1 := (hh.2.trans_le (min_le_right _ _)).le
  obtain ⟨hreg,hbase,hE,hsc⟩ := hall h ⟨hh.1,hh.2.trans_le (min_le_left _ _)⟩
  have hc : finite_metric (μ h) J := fun j hj =>
    (hreg j hj).1.continuousOn.mono K_sub_U
  obtain ⟨θ,hθ⟩ := chord_angle hne
  obtain ⟨hd₀,hd,_⟩ := first_variation hJ hc hbase hE (hreg 1 hJ).2.1 hz hz' hθ
  have hdiam : ‖z'-z‖ ≤ 1 := by
    have ha := mem_closedBall.mp hz
    have hb := mem_closedBall.mp hz'
    rw [dist_zero_right] at ha hb
    linarith [norm_sub_le z' z]
  change |diskDistance (μ h) J z z' 1 - ∑ j ∈ Finset.range (1+1),
    distanceCoeff (diskDistance (μ h) J z z') j| ≤ (2*C)*h^m
  rw [mul_assoc (2:ℝ) C (h^m)]
  refine first_tail hd ?_
  intro u hu
  rw [hd₀]
  have hδ (x : Plane) (hx : x ∈ K) :
      |metricValue (μ h) J x u - 1| ≤ C*h^m*|u| := by
    have hx' := K_sub_U hx
    refine scaled_to_metric hh₀ hh₁ (base_metric hbase hE hx') ?_ hu
    intro t ht
    simpa only [norm_iteratedFDeriv_zero,iteratedDeriv_one,Real.norm_eq_abs,
      Nat.cast_zero,sub_zero] using hsc 1 (by omega) 0 (by omega) x hx' t ht
  exact (distance_near_flat hc hz hz' (direction_unit θ) hθ hδ).trans
    (mul_le_of_le_one_right (by positivity) hdiam)

/-- Full remainder clause of TravelConclusion for J=1. This statement
is deliberately separate from neighborhood C¹ regularity. -/
theorem travel_remainder_one {m : ℝ} {μ : ℝ → MetricJet} {Φ : ℝ → PhaseJet}
    (hin : TravelInput 1 m μ Φ) :
    ∀ c₀ : ℝ, 0 < c₀ → ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀,
      ∀ z ∈ K, ∀ z' ∈ K, c₀ ≤ ‖z'-z‖ →
        let d := diskDistance (μ h) 1 z z'
        |d 1 - ∑ j ∈ Finset.range (1+1), distanceCoeff d j| ≤ C*h^((1:ℕ)+1) := by
  have hm := hin.2.1
  obtain ⟨C,h₀,hC,hh₀,hh⟩ := travel_first_tail hin
  intro c₀ hc
  refine ⟨C,min h₀ 1,hC,lt_min hh₀ zero_lt_one,?_⟩
  intro h hu z hz z' hz' hd
  have hne : z ≠ z' := by
    intro he
    rw [he,sub_self,norm_zero] at hd
    exact hc.not_ge hd
  have ht := hh h ⟨hu.1,hu.2.trans_le (min_le_left _ _)⟩ z hz z' hz' hne
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have hle : h ≤ 1 := (hu.2.trans_le (min_le_right _ _)).le
  have hp := Real.rpow_le_rpow_of_exponent_ge hu.1 hle (show (2:ℝ) ≤ m by linarith)
  simpa only [Real.rpow_two] using hp

#print axioms chord_angle
#print axioms sqrt_lipschitz_at_one
#print axioms distance_near_flat
#print axioms scaled_differentiable
#print axioms scaled_mvt
#print axioms scaled_to_metric
#print axioms derivative_bound
#print axioms first_tail
#print axioms travel_first_tail
#print axioms travel_remainder_one
end Helmholtz.Concentration.BTwo
end
