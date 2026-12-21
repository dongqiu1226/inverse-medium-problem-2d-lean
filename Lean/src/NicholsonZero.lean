import NicholsonOrder

/-!
Lemma 2.3 and the radial kernel used in Lemma 5.8. This proof uses
only the nonnegative Nicholson integral for the norm bound. Scalar
measurability additionally needs information about the phase; only
positive arguments occur in the radial extension.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace Helmholtz.Radial
namespace ZeroOrder

abbrev ray : Measure ℝ := volume.restrict (Ioi 0)

theorem finite_exponential {a : ℝ} (ha : 0 < a) (C b : ℝ) :
    (∫ t in (0:ℝ)..b, C*Real.exp (-a*t)) = C/a*(1-Real.exp (-a*b)) := by
  let G := fun t : ℝ => -(C/a)*Real.exp (-a*t)
  have hd (x : ℝ) : HasDerivAt G (C*Real.exp (-a*x)) x := by
    convert ((((hasDerivAt_id' x).const_mul (-a)).exp).const_mul (-(C/a))) using 1
    <;> first | rfl | (field_simp <;> ring)
  have hi : Continuous (fun t : ℝ => C*Real.exp (-a*t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi.intervalIntegrable _ _)]
  simp only [G,mul_zero,Real.exp_zero]
  ring

/-- No improper-integral identity is needed. Monotone truncation
of the given integrable function suffices. -/
theorem ray_bound {f : ℝ → ℝ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hi : Integrable f ray) (hb : ∀ᵐ t ∂ray, 0 ≤ f t ∧ f t ≤ C*Real.exp (-a*t)) :
    (∫ t, f t ∂ray) ≤ C/a := by
  let g := fun n : ℕ => (Iic (n:ℝ)).indicator f
  have hg (n : ℕ) : Integrable (g n) ray := hi.indicator measurableSet_Iic
  have hm : ∀ᵐ t ∂ray, Monotone (fun n => g n t) := by
    filter_upwards [hb] with t ht
    intro n m hnm
    by_cases hn : t ∈ Iic (n:ℝ)
    · have hm' : t ∈ Iic (m:ℝ) := le_trans (mem_Iic.mp hn) (by exact_mod_cast hnm)
      simp only [g,indicator_of_mem hn,indicator_of_mem hm',le_refl]
    · by_cases hm' : t ∈ Iic (m:ℝ)
      · simp only [g,indicator_of_notMem hn,indicator_of_mem hm']
        exact ht.1
      · simp only [g,indicator_of_notMem hn,indicator_of_notMem hm',le_refl]
  have ht : ∀ᵐ t ∂ray, Tendsto (fun n => g n t) atTop (𝓝 (f t)) := by
    filter_upwards with t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop t)] with n hn
    exact (indicator_of_mem (mem_Iic.mpr hn) f).symm
  apply le_of_tendsto (integral_tendsto_of_tendsto_of_monotone hg hi hm ht)
  refine Eventually.of_forall fun n => ?_
  have hn : (0:ℝ) ≤ n := by positivity
  have hset : Iic (n:ℝ) ∩ Ioi (0:ℝ) = Ioc 0 (n:ℝ) := by ext x; simp [and_comm]
  have hl : IntegrableOn f (Ioc 0 (n:ℝ)) :=
    IntegrableOn.mono_set hi (fun _ hx => hx.1)
  have he : Continuous (fun t : ℝ => C*Real.exp (-a*t)) := by fun_prop
  have hj := he.intervalIntegrable (μ := volume) 0 (n:ℝ)
  have hs : ∀ᵐ t ∂(volume.restrict (Ioc 0 (n:ℝ))), 0 ≤ f t ∧
      f t ≤ C*Real.exp (-a*t) := by
    rw [← hset, ← Measure.restrict_restrict measurableSet_Iic]
    exact ae_restrict_of_ae hb
  dsimp only [g]
  rw [integral_indicator measurableSet_Iic,ray,Measure.restrict_restrict measurableSet_Iic,hset]
  refine (integral_mono_ae hl hj.1 (hs.mono fun _ h => h.2)).trans ?_
  rw [← intervalIntegral.integral_of_le hn, finite_exponential ha]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)

theorem sinh_lower {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  let G := fun x => Real.sinh x - x
  have hd (x : ℝ) : HasDerivAt G (Real.cosh x-1) x :=
    (Real.hasDerivAt_sinh x).sub (hasDerivAt_id' x)
  have hm : MonotoneOn G (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv]
      exact sub_nonneg.mpr (Real.one_le_cosh _)
  have h := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simpa only [G, Real.sinh_zero, sub_zero, sub_nonneg] using h

theorem kernel_bound {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (u : ℝ) :
    0 ≤ weight 0 x (t,u) ∧ weight 0 x (t,u) ≤
      1*Real.exp (-(x*Real.exp u)*t) := by
  simp only [weight,Nat.cast_zero,mul_zero,zero_mul,Real.cosh_zero,mul_one,one_mul]
  refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
  have hc : Real.exp u ≤ 2*Real.cosh u := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-u)]
  have hl := mul_le_mul (sinh_lower ht.le) hc (Real.exp_pos _).le
    (Real.sinh_nonneg_iff.mpr ht.le)
  linarith [mul_le_mul_of_nonneg_left hl hx.le]

theorem quadrant_measure : (volume : Measure (ℝ × ℝ)).restrict quadrant = ray.prod ray := by
  unfold quadrant ray
  rw [Measure.prod_restrict] <;> rfl

theorem mass_bound {x : ℝ} (hx : 0 < x) (hi : IntegrableOn (weight 0 x) quadrant) :
    (∫ q in quadrant, weight 0 x q) ≤ 1/x := by
  unfold IntegrableOn at hi
  rw [quadrant_measure] at hi ⊢
  let G := fun u : ℝ => ∫ t, weight 0 x (t,u) ∂ray
  have hsw : Integrable (fun p : ℝ × ℝ => weight 0 x (p.2,p.1)) (ray.prod ray) := hi.swap
  obtain ⟨hi₀,hi₁⟩ := (integrable_prod_iff hsw.aestronglyMeasurable).mp hsw
  have hg : Integrable G ray := by
    have hn (t u : ℝ) : ‖weight 0 x (t,u)‖ = weight 0 x (t,u) := by
      rw [Real.norm_eq_abs,abs_of_nonneg]
      exact mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
    simpa only [G,hn] using hi₁
  have hs : ∀ᵐ u ∂ray, 0 ≤ G u ∧ G u ≤ (1/x)*Real.exp (-(1:ℝ)*u) := by
    filter_upwards [hi₀] with u hu
    have hb : ∀ᵐ t ∂ray, 0 ≤ weight 0 x (t,u) ∧ weight 0 x (t,u) ≤
        1*Real.exp (-(x*Real.exp u)*t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact kernel_bound hx ht u
    refine ⟨integral_nonneg_of_ae (hb.mono fun _ h => h.1), ?_⟩
    have hr := ray_bound (f := fun t => weight 0 x (t,u)) (a := x*Real.exp u)
      (by positivity) zero_le_one hu hb
    simpa only [G, neg_one_mul, Real.exp_neg, one_div, mul_inv] using hr
  have hu := ray_bound (a := 1) zero_lt_one (by positivity : 0 ≤ 1/x) hg hs
  rw [integral_prod_symm _ hi]
  simpa only [G, div_one] using hu

end ZeroOrder

theorem zero_decay {H : Profile} (h : Nicholson H) {x : ℝ} (hx : 0 < x) :
    ‖H 0 x‖ ≤ 2 / Real.sqrt x := by
  obtain ⟨hi,he⟩ := h 0 x hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,div_pow,Real.sq_sqrt hx.le]
  refine (mul_le_mul_of_nonneg_left (ZeroOrder.mass_bound hx hi) (by positivity)).trans ?_
  have hc : 8/π^2 ≤ 4 := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by nlinarith [Real.pi_gt_three])
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/x)).trans_eq (by ring)

/-- Only the positive-axis differential relations are used to handle
the phase. The value at the origin is arbitrary. -/
theorem zero_measurable {H : Profile} (d : Relations H) :
    Measurable (fun x => H 0 |x|) := by
  let f := fun x : ℝ => H 0 |x|
  have hc (x : ℝ) (hx : x ≠ 0) : ContinuousAt f x :=
    (d.1 _ (abs_pos.mpr hx)).continuousAt.comp continuous_abs.continuousAt
  refine measurable_of_isOpen ?_
  intro s hs
  have ho : IsOpen (f ⁻¹' s ∩ ({0} : Set ℝ)ᶜ) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    exact inter_mem ((hc x hx.2) (hs.mem_nhds hx.1))
      (isOpen_compl_singleton.mem_nhds hx.2)
  by_cases hz : f 0 ∈ s
  · have he : f ⁻¹' s = (f ⁻¹' s ∩ ({0} : Set ℝ)ᶜ) ∪ {0} := by
      ext x
      by_cases hx : x = 0 <;> simp [hx,hz]
    exact he.symm ▸ (ho.measurableSet.union (measurableSet_singleton 0))
  · have he : f ⁻¹' s = f ⁻¹' s ∩ ({0} : Set ℝ)ᶜ := by
      ext x
      by_cases hx : x = 0 <;> simp [hx,hz]
    exact he.symm ▸ ho.measurableSet

open ZeroOrder
#print axioms finite_exponential
#print axioms ray_bound
#print axioms sinh_lower
#print axioms kernel_bound
#print axioms quadrant_measure
#print axioms mass_bound
#print axioms zero_decay
#print axioms zero_measurable

end Helmholtz.Radial
end
