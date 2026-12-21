import CircleEndpoint

/- Lemma 5.9, Euclidean chords. Uniform non-grazing is deduced from
the compact box for every exceptional line at sufficiently large N.
The weighted integral is an integral on the slope-intercept plane.
Identifying it with an image measure requires applying a change
of variables on the actual boundary charts. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines

def lineDistance (s : Plane) := s 1 / Real.sqrt (1+(s 0)^2)

def chordDomain (R : ℝ) (s : Plane) :=
  {x : ℝ | x^2 + (s 1 + s 0*x)^2 ≤ R^2}

def arcChord (q : Plane → ℝ) (R : ℝ) (s : Plane) :=
  ∫ x in chordDomain R s, Real.sqrt (1+(s 0)^2) * q !₂[x,s 1 + s 0*x]

theorem arcChord_of_box {q : Plane → ℝ} {c R : ℝ} (hc : 0 < c) (hR : 4*c ≤ R)
    (hs : tsupport q ⊆ {z : Plane | |z 0| ≤ c ∧ |z 1| ≤ c}) (s : Plane) :
    arcChord q R s = Real.sqrt (1+(s 0)^2) * lineIntegral q s := by
  have hm : MeasurableSet (chordDomain R s) :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  unfold arcChord lineIntegral
  rw [← integral_indicator hm,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ chordDomain R s
  · rw [indicator_of_mem hx]
  rw [indicator_of_notMem hx]
  have hz : q !₂[x,s 1 + s 0*x] = 0 := by
    by_contra h
    have hbox := hs (subset_closure
      (show (!₂[x,s 1 + s 0*x] : Plane) ∈ Function.support q from h))
    have ha : |x| ≤ c ∧ |s 1 + s 0*x| ≤ c := by simpa using hbox
    apply hx
    change x^2 + (s 1 + s 0*x)^2 ≤ R^2
    have h₀ := pow_le_pow_left₀ (abs_nonneg _) ha.1 2
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) ha.2 2
    rw [sq_abs] at h₀ h₁
    nlinarith [pow_le_pow_left₀ (by positivity) hR 2]
  rw [hz,mul_zero]

theorem box_line_support {q : Plane → ℝ} {c : ℝ}
    (hs : tsupport q ⊆ {z : Plane | |z 0| ≤ c ∧ |z 1| ≤ c}) :
    tsupport (lineIntegral q) ⊆ {s : Plane | |s 1| ≤ c + |s 0| * c} := by
  apply closure_minimal _ (isClosed_le (by fun_prop) (by fun_prop))
  intro s he
  by_contra h
  apply he
  unfold lineIntegral
  have hz (x : ℝ) : q !₂[x,s 1+s 0*x] = 0 := by
    by_contra hn
    have hbox := hs (subset_closure
      (show (!₂[x,s 1+s 0*x] : Plane) ∈ Function.support q from hn))
    have ha : |x| ≤ c ∧ |s 1+s 0*x| ≤ c := by simpa using hbox
    apply h
    change |s 1| ≤ c + |s 0| * c
    have ht := abs_sub (s 1+s 0*x) (s 0*x)
    rw [add_sub_cancel_right,abs_mul] at ht
    exact ht.trans (add_le_add ha.2 (mul_le_mul_of_nonneg_left ha.1 (abs_nonneg _)))
  simp [hz]

theorem slope_length (σ : ℝ) :
    1 ≤ Real.sqrt (1+σ^2) ∧ |σ| ≤ Real.sqrt (1+σ^2) := by
  have hn := Real.sqrt_nonneg (1+σ^2)
  have he := Real.sq_sqrt (show 0 ≤ 1+σ^2 by positivity)
  exact ⟨le_of_sq_le_sq (by nlinarith [sq_nonneg σ]) hn,
    le_of_sq_le_sq (by rw [sq_abs]; linarith) hn⟩

theorem box_distance {q : Plane → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : tsupport q ⊆ {z : Plane | |z 0| ≤ c ∧ |z 1| ≤ c})
    {s : Plane} (he : s ∈ tsupport (lineIntegral q)) :
    |lineDistance s| ≤ 2*c := by
  have hp : |s 1| ≤ c + |s 0| *c := box_line_support hs he
  obtain ⟨h₁,h₂⟩ := slope_length (s 0)
  have h₃ := zero_lt_one.trans_le h₁
  rw [lineDistance,abs_div,abs_of_pos h₃,div_le_iff₀ h₃]
  nlinarith [mul_le_mul_of_nonneg_right h₁ hc.le,mul_le_mul_of_nonneg_right h₂ hc.le]

def chartWeight (R : ℝ) (s : Plane) :=
  CircleChart.arcJac R (s 0) (s 1) + CircleChart.reverseArcJac R (s 0) (s 1)

theorem chartWeight_le {c R : ℝ} (hc : 0 < c) (hR : 4*c ≤ R)
    {s : Plane} (hs : |lineDistance s| ≤ 2*c) : chartWeight R s ≤ 8*R := by
  have hr : 0 < R := by linarith
  have hlt : |lineDistance s| < R := by linarith
  have ht : |lineDistance s| ≤ R/2 := by linarith
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hsq
  have hn : 0 ≤ R^2 - (lineDistance s)^2 := by nlinarith
  have hb : R/2 ≤ Real.sqrt (R^2 - (lineDistance s)^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hn]
    nlinarith
  have hz : R/2 ≤ Real.sqrt (R^2 - (lineDistance s)^2) *
      (Real.sqrt (1+(s 0)^2))^3 :=
    hb.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (one_le_pow₀ (slope_length (s 0)).1))
  unfold chartWeight
  rw [CircleChart.two_orderings (σ := s 0) (p := s 1) hr hlt]
  change 4*R^2 / (Real.sqrt (R^2 - (lineDistance s)^2) *
    (Real.sqrt (1+(s 0)^2))^3) ≤ 8*R
  apply (div_le_iff₀ ((half_pos hr).trans_le hz)).mpr
  exact le_trans (le_of_eq (by ring : 4*R^2 = 8*R*(R/2)))
    (mul_le_mul_of_nonneg_left hz (by positivity))

/-- Weighted exceptional integral and exact chord cancellation. The
threshold and constants are independent of N, a, and the line. -/
theorem weighted_profile_exception {c R : ℝ} {r D : ℕ}
    (hc : 0 < c) (hR : 4*c ≤ R) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ) (C N₀ : ℝ),
      AreaWitness c r D q G ∧ 0 < C ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N →
        volume (profileException q N) ≤ ENNReal.ofReal (C / N^2) ∧
        (∀ s ∈ profileException q N, |lineDistance s| ≤ 2*c) ∧
        (∫⁻ s in profileException q N, ENNReal.ofReal (chartWeight R s)) ≤
          ENNReal.ofReal (8*R*C / N^2) ∧
        (∀ a : ℝ, ∀ s ∉ profileException q N, arcChord (profile q N a) R s = 0) := by
  obtain ⟨q,G,C,J,H,E,hw,hC,_,_,_,_,hf⟩ := affine_profile_family hc hr hD
  refine ⟨q,G,C,max 1 (H/c),hw,hC,le_max_left _ _,?_⟩
  intro N hN
  have hn := (le_max_left _ _).trans hN
  have hpos := zero_lt_one.trans_le hn
  have hH : H/N ≤ c := by
    rw [div_le_iff₀ hpos,mul_comm]
    exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans hN)
  obtain ⟨hvol,hprop⟩ := hf N hn
  have hb (a : ℝ) : tsupport (profile q N a) ⊆
      {z : Plane | |z 0| ≤ c ∧ |z 1| ≤ c} := by
    intro z hz
    have ht := (hprop a).2.2.2.1 hz
    exact ⟨ht.1,ht.2.trans hH⟩
  have hd (s : Plane) (hs : s ∈ profileException q N) : |lineDistance s| ≤ 2*c := by
    rw [← profile_support_eq q hpos (one_ne_zero : (1:ℝ) ≠ 0)] at hs
    exact box_distance hc (hb 1) hs
  refine ⟨hvol,hd,?_,?_⟩
  · have hbound : ∀ᵐ s ∂(volume.restrict (profileException q N)),
        ENNReal.ofReal (chartWeight R s) ≤ ENNReal.ofReal (8*R) := by
      filter_upwards [ae_restrict_mem (profileException_closed q N).measurableSet] with s hs
      exact ENNReal.ofReal_le_ofReal (chartWeight_le hc hR (hd s hs))
    have hrad : 0 < R := by linarith
    calc
      _ ≤ ∫⁻ _s in profileException q N, ENNReal.ofReal (8*R) := lintegral_mono_ae hbound
      _ = ENNReal.ofReal (8*R) * volume (profileException q N) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (8*R) * ENNReal.ofReal (C/N^2) := by
        exact mul_le_mul_of_nonneg_left hvol (bot_le)
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity),mul_div_assoc]
  · intro a s hs
    rw [arcChord_of_box hc hR (hb a),off_profileException hs,mul_zero]

#print axioms arcChord_of_box
#print axioms box_line_support
#print axioms slope_length
#print axioms box_distance
#print axioms chartWeight_le
#print axioms weighted_profile_exception
end Helmholtz.Concentration.Lines
end
