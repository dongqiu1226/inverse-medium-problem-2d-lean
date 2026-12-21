import ShellMultipliers

/-!
Proposition 4.1. Class C. Estimate the measured term from a weak
identity on a continuous frequency window. Both powers of the scale
are kept explicit pending verification against the manuscript.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open Set MeasureTheory

def band (e : ℝ → ℝ) (a b h : ℝ) :=
  Real.sqrt (∫ k in Icc (a/h) (b/h), e k ^ 2)

theorem band_nonneg (e : ℝ → ℝ) (a b h : ℝ) : 0 ≤ band e a b h :=
  Real.sqrt_nonneg _

theorem band_mono {e : ℝ → ℝ} {a b A B h t : ℝ}
    (hi : IntegrableOn (fun k => e k ^ 2) (Icc (A/h) (B/h)))
    (hs : Icc (a/t) (b/t) ⊆ Icc (A/h) (B/h)) :
    band e a b t ≤ band e A B h := by
  apply Real.sqrt_le_sqrt
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => hs hx)

theorem square_test {s E J : ℝ} (hs : 0 ≤ s) (he : 0 ≤ E) (hj : 0 ≤ J)
    (test : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 2*p*q*s ≤ p^2*E+q^2*J) :
    s^2 ≤ E*J := by
  rcases he.eq_or_lt with h | h
  · subst E
    have ht := test (J+1) s (by positivity) hs
    have hzero : s^2 ≤ 0 := by nlinarith only [ht,mul_nonneg hj (sq_nonneg s)]
    rwa [zero_mul]
  · apply le_of_mul_le_mul_left _ h
    nlinarith only [test s E hs he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Cauchy–Schwarz with one external scalar majorant and one measured
vector. In particular, the zero-data case needs no division. -/
theorem measurement_bound {μ : Measure ℝ} {e : ℝ → ℝ} {y z : ℝ → E}
    (he : Integrable (fun k => e k ^ 2) μ)
    (hz : Integrable (fun k => ‖z k‖^2) μ)
    (hw : Integrable (fun k => inner ℂ (z k) (y k)) μ)
    (hy : ∀ᵐ k ∂μ, ‖y k‖ ≤ |e k|) :
    ‖∫ k, inner ℂ (z k) (y k) ∂μ‖ ^ 2 ≤
      (∫ k, e k ^ 2 ∂μ) * (∫ k, ‖z k‖^2 ∂μ) := by
  refine square_test (norm_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) ?_
  intro p q hp hq
  let w := fun k => inner ℂ (z k) (y k)
  have h₁ := hw.norm.const_mul (2*p*q)
  have h₂ := (he.const_mul (p^2)).add (hz.const_mul (q^2))
  have hcomp : ∀ᵐ k ∂μ, 2*p*q*‖w k‖ ≤ p^2*e k^2+q^2*‖z k‖^2 := by
    filter_upwards [hy] with k hk
    have hmul : ‖w k‖ ≤ ‖z k‖ * |e k| :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2*p*q)).trans ?_
    have hsq := sq_nonneg (p*|e k| - q*‖z k‖)
    rw [sub_sq,mul_pow,sq_abs] at hsq
    nlinarith only [hsq]
  have hint := integral_mono_ae h₁ h₂ hcomp
  simp only [Pi.add_apply] at hint
  rw [integral_add (he.const_mul (p^2)) (hz.const_mul (q^2)),
    integral_const_mul,integral_const_mul,integral_const_mul] at hint
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (by positivity : 0 ≤ 2*p*q)).trans hint

/-- The data and the dual test family live in the same complex
Hilbert space. A Hilbert–Schmidt angular kernel can be represented by
its square summable coordinates. -/
theorem observation {g : Signal} {y : ℝ → E} {z : Signal → ℝ → E} {e : ℝ → ℝ}
    {a b h D : ℝ} (hd : 0 ≤ D)
    (he : IntegrableOn (fun k => e k ^ 2) (Icc (a/h) (b/h)))
    (hy : ∀ k ∈ Icc (a/h) (b/h), ‖y k‖ ≤ |e k|)
    (test : ∀ v : Signal,
      IntegrableOn (fun k => ‖z v k‖^2) (Icc (a/h) (b/h)) ∧
      (∫ k in Icc (a/h) (b/h), ‖z v k‖^2) ≤ (D*‖v‖)^2 ∧
      IntegrableOn (fun k => inner ℂ (z v k) (y k)) (Icc (a/h) (b/h)) ∧
      inner ℂ v g = ∫ k in Icc (a/h) (b/h), inner ℂ (z v k) (y k)) :
    ‖g‖ ≤ D * band e a b h := by
  obtain ⟨hi,hb,hw,ht⟩ := test g
  have hy' : ∀ᵐ k ∂volume.restrict (Icc (a/h) (b/h)), ‖y k‖ ≤ |e k| :=
    (ae_restrict_mem measurableSet_Icc).mono fun k hk => hy k hk
  have hc := measurement_bound he hi hw hy'
  rw [← ht,← inner_self_re_eq_norm,inner_self_eq_norm_sq] at hc
  have he₀ : 0 ≤ ∫ k in Icc (a/h) (b/h), e k^2 := integral_nonneg fun _ => sq_nonneg _
  have h₁ := hc.trans (mul_le_mul_of_nonneg_left hb he₀)
  have h₂ := Real.sqrt_le_sqrt h₁
  rw [Real.sqrt_sq (sq_nonneg _),Real.sqrt_mul he₀,Real.sqrt_sq (by positivity)] at h₂
  by_cases hg : ‖g‖ = 0
  · rw [hg]
    exact mul_nonneg hd (band_nonneg _ _ _ _)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg))
  unfold band
  nlinarith only [h₂]


theorem observation_error {u R : Signal} {y : ℝ → E} {z : Signal → ℝ → E}
    {e : ℝ → ℝ} {a b h D Z : ℝ} (hd : 0 ≤ D) (hr : ‖R‖ ≤ Z)
    (he : IntegrableOn (fun k => e k ^ 2) (Icc (a/h) (b/h)))
    (hy : ∀ k ∈ Icc (a/h) (b/h), ‖y k‖ ≤ |e k|)
    (test : ∀ v : Signal,
      IntegrableOn (fun k => ‖z v k‖^2) (Icc (a/h) (b/h)) ∧
      (∫ k in Icc (a/h) (b/h), ‖z v k‖^2) ≤ (D*‖v‖)^2 ∧
      IntegrableOn (fun k => inner ℂ (z v k) (y k)) (Icc (a/h) (b/h)) ∧
      inner ℂ v (u-R) = ∫ k in Icc (a/h) (b/h), inner ℂ (z v k) (y k)) :
    ‖u‖ ≤ D * band e a b h + Z := by
  have ht := observation hd he hy test
  exact (show ‖u‖ ≤ ‖u-R‖ + ‖R‖ by
    simpa only [sub_add_cancel] using norm_add_le (u-R) R).trans (add_le_add ht hr)

/-- All physical windows are contained in one interval. No powers of
the scale or support assumptions are needed for this choice. -/
theorem enclose_windows (s : Finset ℝ) (hs : ∀ t ∈ s, 0 < t)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ A B : ℝ, 0 < A ∧ A < B ∧
      ∀ t ∈ s, ∀ h : ℝ, 0 < h →
        Icc (a/(t*h)) (b/(t*h)) ⊆ Icc (A/h) (B/h) := by
  classical
  let r := insert (1 : ℝ) s
  have hr : r.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image r (fun t => a/t) hr
  obtain ⟨y,_,hmax⟩ := Finset.exists_max_image r (fun t => b/t) hr
  have hx' : 0 < x := by
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]; exact zero_lt_one
    · exact hs _ h
  refine ⟨a/x,b/y,div_pos ha hx',?_,?_⟩
  · have h1 := hmin 1 (Finset.mem_insert_self _ _)
    have h2 := hmax 1 (Finset.mem_insert_self _ _)
    rw [div_one] at h1 h2
    exact lt_of_le_of_lt h1 (hab.trans_le h2)
  · intro t ht h hh
    have htr : t ∈ r := Finset.mem_insert_of_mem ht
    have ht' := hs _ ht
    rw [show a/(t*h) = a/t/h by field_simp [ht'.ne',hh.ne'],
      show b/(t*h) = b/t/h by field_simp [ht'.ne',hh.ne']]
    exact Icc_subset_Icc (div_le_div_of_nonneg_right (hmin _ htr) hh.le)
      (div_le_div_of_nonneg_right (hmax _ htr) hh.le)

theorem sum_windows {s : Finset ℝ} (hs : ∀ t ∈ s, 0 < t)
    {h a b A B C α β V : ℝ} (hh : 0 < h) (hc : 0 ≤ C) (hv : 0 ≤ V)
    {e : ℝ → ℝ} (hi : IntegrableOn (fun k => e k^2) (Icc (A/h) (B/h)))
    (incl : ∀ t ∈ s, Icc (a/(t*h)) (b/(t*h)) ⊆ Icc (A/h) (B/h))
    {u : ℝ → Signal}
    (bd : ∀ t ∈ s, ‖u (t*h)‖ ≤ C*(t*h)^α * band e a b (t*h) + C*(t*h)^β * V) :
    (∑ t ∈ s, ‖u (t*h)‖) ≤
      (∑ t ∈ s, C*t^α) * (h^α * band e A B h) +
      (∑ t ∈ s, C*t^β) * (h^β * V) := by
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro t ht
  have ht₀ := hs t ht
  refine (bd t ht).trans ((add_le_add (mul_le_mul_of_nonneg_left
    (band_mono hi (incl t ht)) (by positivity : 0 ≤ C*(t*h)^α)) (le_refl _)).trans_eq ?_)
  rw [Real.mul_rpow ht₀.le hh.le,Real.mul_rpow ht₀.le hh.le]
  ring

#print axioms band_nonneg
#print axioms band_mono
#print axioms square_test
#print axioms measurement_bound
#print axioms observation
#print axioms observation_error
#print axioms enclose_windows
#print axioms sum_windows

end Helmholtz.Nontrapping.EscapeGraph
end
