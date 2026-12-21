import GeArcDivision

/-!
Lemma 5.6, lines 1803–1841. Classification C.
Integration by parts with the finite interval boundary term retained.
The first boundary cost is not estimated by the second derivative,
which is important in the small-s regime.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {a b R M κ : ℝ} {f g h : Scalar}

theorem arc_mem (hab : a ≤ b) (κ : ℝ) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun x ↦ quad κ x * (f x:ℂ)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (quad_cont κ).continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hf)

theorem arc_weight (hab : a ≤ b) (κ : ℝ) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hfg : ∀ x ∈ Icc a b, |f x| ≤ g x) :
    ‖osc κ a b f‖ ≤ ∫ x in a..b, g x := by
  unfold osc
  calc
    _ ≤ ∫ x in a..b, ‖quad κ x * (f x:ℂ)‖ := by
      simp only [intervalIntegral.integral_of_le hab]
      exact norm_integral_le_integral_norm _
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab (arc_mem hab κ hf).norm
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hg))
      intro x hx
      rw [norm_mul,norm_quad,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact hfg _ hx

theorem arc_bound (hab : a ≤ b) (κ : ℝ) (hf : ContinuousOn f (Icc a b))
    (hb : ∀ x ∈ Icc a b, |f x| ≤ M) : ‖osc κ a b f‖ ≤ (b-a)*M := by
  exact (arc_weight hab κ hf continuousOn_const hb).trans_eq
    (by rw [intervalIntegral.integral_const,smul_eq_mul])

theorem arc_join {c : ℝ} (h₁ : a ≤ b) (h₂ : b ≤ c) (κ : ℝ)
    (hf : ContinuousOn f (Icc a c)) :
    osc κ a c f = osc κ a b f + osc κ b c f :=
  (intervalIntegral.integral_add_adjacent_intervals
    (arc_mem h₁ κ (hf.mono (Icc_subset_Icc le_rfl h₂)))
    (arc_mem h₂ κ (hf.mono (Icc_subset_Icc h₁ le_rfl)))).symm

theorem arc_parts (ha : 0 < a) (hab : a ≤ b) (κ : ℝ)
    (hf : ContinuousOn f (Icc a b)) (hd : First (divide f) g a b) :
    rate κ * osc κ a b f = edge κ a b (divide f) - osc κ a b g := by
  let D := fun x ↦ quad κ x * (divide f x:ℂ)
  let G := fun x ↦ rate κ * (quad κ x * (f x:ℂ)) + quad κ x * (g x:ℂ)
  have hder (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt D (G x) x := by
    have hx₀ : (x:ℂ) ≠ 0 := by exact_mod_cast (ha.trans_le hx.1).ne'
    have hl := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hd.1 x hx)
    have hh := (quad_diff κ x).mul hl
    unfold D G
    refine hh.congr_deriv ?_
    simp only [Function.comp_apply,Complex.ofRealCLM_apply,divide,Complex.ofReal_div]
    field_simp <;> ring
  have hi := (arc_mem hab κ hf).const_mul (rate κ)
  have hj := arc_mem hab κ hd.2
  have ht : (∫ x in a..b, G x) = D b - D a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hi.add hj)
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact hder x hx
  unfold G at ht
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul] at ht
  exact eq_sub_of_add_eq ht

theorem norm_rate (κ : ℝ) : ‖rate κ‖ = |κ| := by
  rw [rate,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem front_edge (ha : 0 < a) (hb : f b = 0) (κ : ℝ) :
    ‖edge κ a b (divide f)‖ = |f a| / a := by
  rw [edge,divide,divide,hb,zero_div,Complex.ofReal_zero,mul_zero,zero_sub,
    norm_neg,norm_mul,norm_quad,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_of_pos ha]

theorem one_part (ha : 0 < a) (hab : a ≤ b) (κ : ℝ)
    (hf : ContinuousOn f (Icc a b)) (hd : First (divide f) g a b) (hb : f b = 0) :
    |κ| * ‖osc κ a b f‖ ≤ |f a|/a + ‖osc κ a b g‖ := by
  rw [← norm_rate,← norm_mul,arc_parts ha hab κ hf hd]
  exact (norm_sub_le _ _).trans_eq (by rw [front_edge ha hb])

theorem two_outer (ha : 0 < a) (hab : a ≤ b) (κ : ℝ)
    (hf : Twice f g h a b) (hb : f b = 0) (hg : g b = 0) :
    |κ|^2 * ‖osc κ a b f‖ ≤
      |κ| * (|f a|/a) + |next f g a|/a + ‖osc κ a b (twice f g h)‖ := by
  have he : next f g b = 0 := by simp [next,hb,hg]
  have h₁ := one_part ha hab κ hf.1.cont (first_divide ha hf.1) hb
  have h₂ := one_part ha hab κ (next_cont ha hf.1) (twice_divide ha hf) he
  linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg κ),h₂]

#print axioms arc_mem
#print axioms arc_weight
#print axioms arc_bound
#print axioms arc_join
#print axioms arc_parts
#print axioms norm_rate
#print axioms front_edge
#print axioms one_part
#print axioms two_outer
end Helmholtz.Simple.FiniteMorse.RealArc
end
