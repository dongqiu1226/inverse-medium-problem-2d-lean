import WindowStone

/-!
Section 4, Lemma 4.3. Integrated jump in a spectral representation.
The normalization and half weights at possible endpoint atoms are proved
directly. This is an auxiliary proof in the C-class argument. Exact
source lines await comparison with the manuscript.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open MeasureTheory Filter
open scoped Topology ComplexConjugate

def mass (ε a b y : ℝ) : ℝ :=
  (Real.arctan ((b-y)/ε) - Real.arctan ((a-y)/ε)) / Real.pi

def gate (r : ℝ) : ℝ := if 0 < r then 1 else if r = 0 then 1/2 else 0

def window (a b y : ℝ) := gate (b-y) - gate (a-y)

theorem window_values {a b : ℝ} (hab : a < b) (y : ℝ) :
    window a b y =
      if y = a ∨ y = b then 1/2 else if a < y ∧ y < b then 1 else 0 := by
  unfold window gate
  rcases lt_trichotomy y a with h | h | h
  · have hb := h.trans hab
    simp [sub_pos.mpr hb, sub_pos.mpr h, h.ne, hb.ne, not_lt_of_ge h.le]
  · subst y
    norm_num [sub_pos.mpr hab]
  · rcases lt_trichotomy y b with k | k | k
    · simp [sub_pos.mpr k, not_lt_of_ge (sub_nonpos.mpr h.le),
        sub_ne_zero.mpr h.ne, h.ne', k.ne, h, k]
    · subst y
      norm_num [not_lt_of_ge (sub_nonpos.mpr hab.le), sub_ne_zero.mpr hab.ne]
    · simp [not_lt_of_ge (sub_nonpos.mpr k.le), not_lt_of_ge (sub_nonpos.mpr h.le),
        sub_ne_zero.mpr k.ne, sub_ne_zero.mpr h.ne, h.ne', k.ne', not_lt_of_ge k.le]

theorem poisson_nonneg {ε : ℝ} (he : 0 < ε) (u : ℝ) : 0 ≤ poisson ε u := by
  unfold poisson
  positivity

theorem continuous_poisson {ε : ℝ} (he : 0 < ε) (y : ℝ) :
    Continuous (fun k => poisson ε (y-k)) := by
  unfold poisson
  exact continuous_const.div (by fun_prop) (fun k => by positivity)

theorem poisson_primitive {ε : ℝ} (he : 0 < ε) (y k : ℝ) :
    HasDerivAt (fun t : ℝ => Real.arctan ((t-y)/ε) / Real.pi)
      (poisson ε (y-k)) k := by
  have hd := ((Real.hasDerivAt_arctan ((k-y)/ε)).comp k
    (((hasDerivAt_id' k).sub_const y).div_const ε)).div_const Real.pi
  convert hd using 1 <;> try rfl
  unfold poisson
  have h₁ : (y-k)^2 + ε^2 ≠ 0 := by positivity
  have h₂ : 1 + ((k-y)/ε)^2 ≠ 0 := by positivity
  field_simp [he.ne', Real.pi_ne_zero, h₁, h₂] <;> ring

theorem poisson_mass {a b ε : ℝ} (hab : a ≤ b) (he : 0 < ε) (y : ℝ) :
    (∫ k in Set.Ioc a b, poisson ε (y-k)) = mass ε a b y := by
  have hi := (continuous_poisson he y).intervalIntegrable (μ := volume) a b
  have hd : ∀ k ∈ Set.uIcc a b, HasDerivAt
      (fun t : ℝ => Real.arctan ((t-y)/ε) / Real.pi) (poisson ε (y-k)) k :=
    fun k _ => poisson_primitive he y k
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, mass, sub_div _ _ Real.pi]

/-- No ε-dependent majorant is needed after integrating in energy. -/
theorem mass_abs (ε a b y : ℝ) : |mass ε a b y| ≤ 1 := by
  unfold mass
  rw [abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  rw [one_mul]
  apply abs_le.mpr
  constructor
  · linarith only [Real.neg_pi_div_two_lt_arctan ((b-y)/ε),
      Real.arctan_lt_pi_div_two ((a-y)/ε)]
  · linarith only [Real.neg_pi_div_two_lt_arctan ((a-y)/ε),
      Real.arctan_lt_pi_div_two ((b-y)/ε)]

theorem ratio_top {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ => c/ε) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr ?_
  intro B
  have hp : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (div_pos hc hp))] with ε he hb
  change 0 < ε at he
  change ε < c / max B 1 at hb
  refine (le_max_left B 1).trans ((le_div_iff₀ he).mpr ?_)
  rw [mul_comm]
  exact ((lt_div_iff₀ hp).mp hb).le

theorem arctan_edge (c : ℝ) :
    Tendsto (fun ε : ℝ => Real.arctan (c/ε)) (𝓝[>] 0)
      (𝓝 ((gate c - 1/2) * Real.pi)) := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have he : (gate c - 1/2) * Real.pi = -(Real.pi / 2) := by
      rw [gate, if_neg (not_lt_of_ge hc.le), if_neg hc.ne]
      ring
    rw [he]
    simpa only [Function.comp_apply, neg_div, Real.arctan_neg, neg_neg] using
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (ratio_top (neg_pos.mpr hc))).neg
  · subst c
    simp [gate]
  · have he : (gate c - 1/2) * Real.pi = Real.pi / 2 := by
      rw [gate, if_pos hc]
      ring
    rw [he]
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (ratio_top hc)

theorem mass_limit (a b y : ℝ) :
    Tendsto (fun ε : ℝ => mass ε a b y) (𝓝[>] 0) (𝓝 (window a b y)) := by
  have he := ((arctan_edge (b-y)).sub (arctan_edge (a-y))).div_const Real.pi
  have htarget :
      ((gate (b-y) - 1/2) * Real.pi - (gate (a-y) - 1/2) * Real.pi) / Real.pi =
      window a b y := by
    unfold window
    field_simp [Real.pi_ne_zero] <;> ring
  rw [htarget] at he
  exact he


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ}

def pairDensity (Φ : Coordinates μ) (f g : Signal) (y : Ω) : ℂ :=
  Φ f y * conj (Φ g y)

theorem density_integrable (Φ : Coordinates μ) (f g : Signal) :
    Integrable (pairDensity Φ f g) μ :=
  L2.integrable_inner (𝕜 := ℂ) (Φ g) (Φ f)

theorem density_measurable (Φ : Coordinates μ) (f g : Signal) :
    Measurable (pairDensity Φ f g) := by
  have hf := (Lp.stronglyMeasurable (Φ f)).measurable
  have hg := (Lp.stronglyMeasurable (Φ g)).measurable
  exact hf.mul (Complex.continuous_conj.measurable.comp hg)

/-- Absolute integrability of the two-variable pairing. The integral
over energy is taken first. The majorizing density is in L¹ by the
L² inner-product estimate, even on an infinite spectral space. -/
theorem flux_integrable [SFinite μ] (hE : Measurable E)
    {a b ε : ℝ} (hab : a ≤ b) (he : 0 < ε)
    (Φ : Coordinates μ) (f g : Signal) :
    Integrable (Function.uncurry (fun k y =>
      (poisson ε (E y-k) : ℂ) * pairDensity Φ f g y))
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
  let ν := volume.restrict (Set.Ioc a b)
  let F := fun p : ℝ × Ω => (poisson ε (E p.2-p.1) : ℂ) * pairDensity Φ f g p.2
  have hd := density_measurable Φ f g
  have hF : StronglyMeasurable F := by
    apply Measurable.stronglyMeasurable
    unfold F poisson
    fun_prop
  change Integrable F (ν.prod μ)
  refine (integrable_prod_iff' hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards with y
    have hc : Continuous (fun k => (poisson ε (E y-k) : ℂ) * pairDensity Φ f g y) :=
      (Complex.continuous_ofReal.comp (continuous_poisson he _)).mul continuous_const
    exact (hc.intervalIntegrable a b).1
  · refine (density_integrable Φ f g).norm.mono_nonneg
      (hF.norm.integral_prod_left' (μ := ν)).aestronglyMeasurable ?_ ?_
    · filter_upwards with y
      exact integral_nonneg (fun _ => norm_nonneg _)
    · filter_upwards with y
      change (∫ k in Set.Ioc a b,
        ‖(poisson ε (E y-k) : ℂ) * pairDensity Φ f g y‖) ≤ ‖pairDensity Φ f g y‖
      have hn (k : ℝ) : ‖(poisson ε (E y-k) : ℂ) * pairDensity Φ f g y‖ =
          poisson ε (E y-k) * ‖pairDensity Φ f g y‖ := by
        rw [norm_mul, Complex.norm_of_nonneg (poisson_nonneg he _)]
      simp_rw [hn]
      rw [integral_mul_const, poisson_mass hab he]
      exact mul_le_of_le_one_left (norm_nonneg _) ((le_abs_self _).trans (mass_abs _ _ _ _))

/-- Fubini is justified by flux_integrable, not by a formal interchange
of a resolvent limit and an integral. -/
theorem integrated_jump [SFinite μ] (hE : Measurable E)
    {a b ε : ℝ} (hab : a ≤ b) (he : 0 < ε)
    (Rp Rm : ℝ → Op)
    (plus : ∀ k, Mult Φ (symbol E 1 k ε) (Rp k))
    (minus : ∀ k, Mult Φ (symbol E (-1) k ε) (Rm k)) (f g : Signal) :
    IntegrableOn (fun k => inner ℂ g (jump (Rp k) (Rm k) f)) (Set.Ioc a b) ∧
    (∫ k in Set.Ioc a b, inner ℂ g (jump (Rp k) (Rm k) f)) =
      ∫ y, (mass ε a b (E y) : ℂ) * pairDensity Φ f g y ∂μ := by
  let F := fun k y => (poisson ε (E y-k) : ℂ) * pairDensity Φ f g y
  have hF := flux_integrable hE hab he Φ f g
  have heq : (fun k => inner ℂ g (jump (Rp k) (Rm k) f)) =
      fun k => ∫ y, F k y ∂μ := by
    funext k
    simpa only [F, pairDensity, mul_assoc] using (jump_pair he (plus k) (minus k) f g).2
  rw [heq]
  refine ⟨hF.integral_prod_left, ?_⟩
  unfold F
  rw [integral_integral_swap hF]
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_mul_const, integral_complex_ofReal, poisson_mass hab he]

theorem window_density_integrable (hE : Measurable E)
    (a b : ℝ) (Φ : Coordinates μ) (f g : Signal) :
    Integrable (fun y => (window a b (E y) : ℂ) * pairDensity Φ f g y) μ := by
  have hg : Measurable gate := by
    unfold gate
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const (Measurable.ite (measurableSet_singleton (0 : ℝ))
        measurable_const measurable_const)
  have hd := density_measurable Φ f g
  refine (density_integrable Φ f g).norm.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold window
    fun_prop
  · filter_upwards with y
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have bound (r : ℝ) : 0 ≤ gate r ∧ gate r ≤ 1 := by
      unfold gate
      split_ifs <;> norm_num
    apply mul_le_of_le_one_left (norm_nonneg _)
    unfold window
    exact abs_le.mpr ⟨by linarith [bound (b-E y), bound (a-E y)],
      by linarith [bound (b-E y), bound (a-E y)]⟩


/-- Stone's integrated formula in the coordinates used in the paper.
The weight is exactly one on the open interval, one half at either
endpoint and zero outside (window_values). No atomlessness assumption
or pointwise real-axis resolvent convergence is used. -/
theorem stone_limit [SFinite μ] (hE : Measurable E)
    {a b : ℝ} (hab : a < b) (Rp Rm : ℝ → ℝ → Op)
    (plus : ∀ ε : ℝ, 0 < ε → ∀ k, Mult Φ (symbol E 1 k ε) (Rp ε k))
    (minus : ∀ ε : ℝ, 0 < ε → ∀ k, Mult Φ (symbol E (-1) k ε) (Rm ε k))
    (f g : Signal) :
    Tendsto (fun ε => ∫ k in Set.Ioc a b,
      inner ℂ g (jump (Rp ε k) (Rm ε k) f)) (𝓝[>] 0)
      (𝓝 (∫ y, (window a b (E y) : ℂ) * pairDensity Φ f g y ∂μ)) := by
  let F := fun ε y => (mass ε a b (E y) : ℂ) * pairDensity Φ f g y
  have hlim : Tendsto (fun ε => ∫ y, F ε y ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y, (window a b (E y) : ℂ) * pairDensity Φ f g y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => ‖pairDensity Φ f g y‖) ?_ ?_ (density_integrable Φ f g).norm ?_
    · filter_upwards with ε
      have hd := density_measurable Φ f g
      have hc : Continuous (mass ε a b) := by unfold mass; fun_prop
      exact ((Complex.continuous_ofReal.measurable.comp
        (hc.measurable.comp hE)).mul hd).aestronglyMeasurable
    · filter_upwards with ε
      filter_upwards with y
      unfold F
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (mass_abs _ _ _ _)
    · filter_upwards with y
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (mass_limit a b (E y))).mul tendsto_const_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (integrated_jump hE hab.le he (Rp ε) (Rm ε) (plus ε he) (minus ε he) f g).2.symm

/-- When the two endpoint level sets are null, the limit is the
ordinary open-interval spectral projection on the same Hilbert space.
Its multiplier identity is sufficient, with no derivative of the
spectral distribution as an input. -/
theorem stone_projection [SFinite μ] (hE : Measurable E)
    {a b : ℝ} (hab : a < b) (Rp Rm : ℝ → ℝ → Op)
    (plus : ∀ ε : ℝ, 0 < ε → ∀ k, Mult Φ (symbol E 1 k ε) (Rp ε k))
    (minus : ∀ ε : ℝ, 0 < ε → ∀ k, Mult Φ (symbol E (-1) k ε) (Rm ε k))
    (noAtoms : ∀ᵐ y ∂μ, E y ≠ a ∧ E y ≠ b) (P : Op)
    (proj : Mult Φ (fun y => if a < E y ∧ E y < b then 1 else 0) P)
    (f g : Signal) :
    Tendsto (fun ε => ∫ k in Set.Ioc a b,
      inner ℂ g (jump (Rp ε k) (Rm ε k) f)) (𝓝[>] 0) (𝓝 (inner ℂ g (P f))) := by
  have heq : inner ℂ g (P f) =
      ∫ y, (window a b (E y) : ℂ) * pairDensity Φ f g y ∂μ := by
    rw [← Φ.inner_map_map g (P f), L2.inner_def]
    apply integral_congr_ae
    filter_upwards [noAtoms, proj f] with y hy hp
    change Φ (P f) y * conj (Φ g y) = _
    rw [hp, window_values hab, if_neg (not_or.mpr hy)]
    by_cases h : a < E y ∧ E y < b <;> simp [h, pairDensity]
  rw [heq]
  exact stone_limit hE hab Rp Rm plus minus f g

#print axioms window_values
#print axioms poisson_nonneg
#print axioms continuous_poisson
#print axioms poisson_primitive
#print axioms poisson_mass
#print axioms mass_abs
#print axioms ratio_top
#print axioms arctan_edge
#print axioms mass_limit
#print axioms density_integrable
#print axioms density_measurable
#print axioms flux_integrable
#print axioms integrated_jump
#print axioms window_density_integrable
#print axioms stone_limit
#print axioms stone_projection

end Helmholtz.Nontrapping.WindowCommutators.Stone
end
