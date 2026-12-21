import Helmholtz.MainSimple

/-!
# Building the witnesses used by the sharp two-norm estimates

This file connects the three constructions to the uniform lower bound
of lines 2097–2167.  The tail, the small-amplitude perturbation estimates
and the geometry inside the small circle remain analytic inputs.  The
data and frequency thresholds below are uniform over all pairs in S.
-/

noncomputable section
open Filter MeasureTheory Helmholtz.Data
open scoped Topology
namespace Helmholtz.Simple

variable {S : Set Medium} {F : Forward} {m d D K δ : ℝ}

/-- Transfer the tail example to the maximum norm using the fixed support. -/
theorem paired_tail {M : ℝ} (htail : PaperTail S F m) (hM : 0 < M)
    (hsup : ∀ a ∈ S, ∀ b ∈ S, energyError a b ≤ M * uniformError a b) :
    ∃ c : ℝ, 0 < c ∧ ∀ K δ : ℝ, 2 ≤ K → 0 < δ → δ ≤ 1 →
      Sample S F energyError K δ (c * effectiveRadius K δ ^ (-m)) ∧
      Sample S F uniformError K δ (c * effectiveRadius K δ ^ (-m)) := by
  obtain ⟨a, ha, ex⟩ := tail_witness htail
  refine ⟨min a (a / M), by positivity, ?_⟩
  intro K δ hK hd hd₁
  obtain ⟨x, hx, y, hy, hdata, hsize⟩ := ex K δ hK hd hd₁
  have hn := Real.rpow_nonneg ((show 0 < K by linarith).le.trans
    (radius_budget (by linarith : 0 < K) hd).1) (-m)
  have hmax : a / M * effectiveRadius K δ ^ (-m) ≤ uniformError x y := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM, mul_comm (uniformError x y)]
    exact hsize.trans (hsup x hx y hy)
  exact ⟨⟨x, hx, y, hy, hdata,
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans hsize⟩,
    ⟨x, hx, y, hy, hdata,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans hmax⟩⟩

/-- The transition δ ≤ K^(-d) implies K ≤ δ^(-1/d). -/
theorem frequency_ceiling (hk : 0 < K) (hd : 0 < d) (hδ : 0 < δ) (hu : δ ≤ K ^ (-d)) :
    K ≤ δ ^ (-(d⁻¹)) := by
  have ht := Real.rpow_le_rpow hδ.le hu (inv_nonneg.mpr hd.le)
  rw [← Real.rpow_mul hk.le, neg_mul, mul_inv_cancel₀ hd.ne', Real.rpow_neg_one] at ht
  rw [Real.rpow_neg hδ.le]
  have hi := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hδ _) ht
  rw [one_div, one_div, inv_inv] at hi
  exact hi

/-- Choose a common threshold for the two exponents before looking at δ. -/
theorem negligible_terms {p q : ℝ} (hm : 5 ≤ m) (hD : 0 < D) (hp : 0 < p) (hpq : p ≤ q) :
    ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ < Real.exp (-(D * K)) →
      (δ / K) ^ p ≤ effectiveRadius K δ ^ (-m) ∧ δ ^ q ≤ effectiveRadius K δ ^ (-m) := by
  let n := ⌈m + 1⌉₊
  let A := D⁻¹ + 1 + Real.log (Real.exp 1 + 1)
  let B := (n.factorial : ℝ) / p ^ n * A ^ m
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (1 / D),
    eventually_ge_atTop (B / D)] with K hk h₁ h₂
  intro δ hδ hδ₁ hfloor
  have ha : 1 ≤ D * K := by rw [mul_comm]; exact (div_le_iff₀ hD).mp h₁
  have hb : B ≤ D * K := by rw [mul_comm]; exact (div_le_iff₀ hD).mp h₂
  exact tiny_rates (D := A) (N := n) hm hk hδ hδ₁ hp hpq hD hfloor.le le_rfl
    (Nat.le_ceil _) ha hb

theorem PerturbationFamily.weaken {J : Medium → Medium → ℝ} {j N c c' : ℝ}
    (h : PerturbationFamily S F J m j K δ N c) (hc : c' ≤ c) (hN : 0 < N) :
    PerturbationFamily S F J m j K δ N c' := by
  obtain ⟨a, ha, b, hb, hsize, hrest⟩ := h
  exact ⟨a, ha, b, hb, (mul_le_mul_of_nonneg_right hc
    (Real.rpow_nonneg hN.le _)).trans hsize, hrest⟩

/-- Only the pre-tolerance estimates of lines 2118–2147 are assumed,
and only when N ≤ K/8. No lower bound on Ω is part of this input. -/
def TwoPerturbations (S : Set Medium) (F : Forward) (m D d : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K ^ (-d) →
    Real.exp (-(D * K)) ≤ δ →
    (perturbationScale m 0 K δ ≤ K / 8 →
      PerturbationFamily S F energyError m 0 K δ (perturbationScale m 0 K δ) c) ∧
    (perturbationScale m 1 K δ ≤ K / 8 →
      PerturbationFamily S F uniformError m 1 K δ (perturbationScale m 1 K δ) c)

/-- Uniform lower samples in both norms.  The lower constant is chosen
before the eventual frequency threshold and before the tolerance. -/
theorem all_samples {T : Type*} [MeasurableSpace T] {μ : Measure T}
    [IsFiniteMeasure μ] {τ : Medium → T → ℝ} {C₂ : Medium → ℝ} {M W : ℝ}
    (hm : 5 ≤ m) (hd : 0 < d) (hD : 0 < D)
    (htail : PaperTail S F m) (hM : 0 < M)
    (hsup : ∀ a ∈ S, ∀ b ∈ S, energyError a b ≤ M * uniformError a b)
    (hW : 0 < W) (hopt : OpticalUpper μ S F C₂ τ W)
    (hconc : PaperConcentration μ S C₂ τ m)
    (hpert : TwoPerturbations S F m D d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K ^ (-d) →
      LowerSamples S F energyError m (m / (m + 1 / 2)) (m + 1 / 2) K δ c ∧
      LowerSamples S F uniformError m (m / (m + 3 / 2)) m K δ c := by
  obtain ⟨a, ha, tail⟩ := paired_tail htail hM hsup
  obtain ⟨b, hb, waves⟩ := hpert
  obtain ⟨u, v, δ₀, hu, hv, hδ₀, conc⟩ := concentration_witness hm (inv_pos.mpr hd) hW hconc hopt
  have hm₀ : 0 < m := by linarith
  have hp₂ : 0 < m / (m + 1 / 2) := by positivity
  have hpMax : 0 < m / (m + 3 / 2) := by positivity
  have hq₂ : m / (m + 1 / 2) ≤ m + 1 / 2 :=
    (div_le_self hm₀.le (show 1 ≤ m + 1 / 2 by linarith)).trans (by linarith)
  have hqMax : m / (m + 3 / 2) ≤ m := div_le_self hm₀.le (by linarith)
  let B := D + 3
  have hB : 0 < B := by unfold B; linarith
  let c := min (min a (a / (8 * B) ^ m)) (min b (min u v))
  have hc : 0 < c := by unfold c; positivity
  have hca : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hct : c * (8 * B) ^ m ≤ a := (le_div_iff₀ (by positivity)).mp
    ((min_le_left _ _).trans (min_le_right _ _))
  have hcb : c ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hcv : c ≤ min u v := (min_le_right _ _).trans (min_le_right _ _)
  have ht := (tendsto_rpow_neg_atTop hd).eventually (gt_mem_nhds hδ₀)
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), waves, ht,
    negligible_terms hm hD hp₂ hq₂, negligible_terms hm hD hpMax hqMax]
    with K hK hw hlim tiny₂ tinyMax
  intro δ hδ hδK
  have hk : 0 < K := by linarith
  have hδ₁ := hδK.trans (Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ K by linarith)
    (neg_nonpos.mpr hd.le))
  have hδk := hδ₁.trans (show 1 ≤ K by linarith)
  have hq := hk.trans_le (radius_budget hk hδ).1
  have hcnt := mul_le_mul_of_nonneg_right hca (Real.rpow_nonneg hq.le (-m))
  obtain ⟨t₂, tMax⟩ := tail K δ hK hδ hδ₁
  have hcPair := conc K δ hK hδ (hδK.trans_lt hlim)
  have hceil := frequency_ceiling hk hd hδ hδK
  have exponents := second_exponents hm
  constructor
  · refine samples_of_regimes hk hδ hδ₁ hc hp₂.le exponents.1 (t₂.weaken hcnt)
      (tiny₂ δ hδ hδ₁) ?_ ?_
    · intro he
      have hn := (perturbation_identities hm (le_refl (0 : ℝ)) hδ hδk).1
      have hq' : effectiveRadius K δ ≤ B * K := Moduli.radius_ceiling hK hD he
      simpa only [add_zero] using oscillatory_witness (j := 0) hm le_rfl zero_le_one hδ hδk
        hc hB hq' hct t₂ (fun low => ((hw δ hδ hδK he).1 low).weaken hcb
          (zero_lt_one.trans_le hn))
    · intro _ hfreq
      obtain ⟨x, hx, y, hy, hxy, h₂, _⟩ := hcPair hfreq hceil
      exact ⟨x, hx, y, hy, hxy, (mul_le_mul_of_nonneg_right
        (hcv.trans (min_le_left _ _)) (Real.rpow_nonneg hδ.le _)).trans h₂⟩
  · refine samples_of_regimes hk hδ hδ₁ hc hpMax.le exponents.2 (tMax.weaken hcnt)
      (tinyMax δ hδ hδ₁) ?_ ?_
    · intro he
      have hn := (perturbation_identities hm zero_le_one hδ hδk).1
      have hq' : effectiveRadius K δ ≤ B * K := Moduli.radius_ceiling hK hD he
      have hx := oscillatory_witness (j := 1) hm zero_le_one le_rfl hδ hδk hc hB hq'
        hct tMax (fun low => ((hw δ hδ hδK he).2 low).weaken hcb (zero_lt_one.trans_le hn))
      rw [show m + 1 / 2 + 1 = m + 3 / 2 by ring] at hx
      exact hx
    · intro _ hfreq
      obtain ⟨x, hx, y, hy, hxy, _, hMax⟩ := hcPair hfreq hceil
      exact ⟨x, hx, y, hy, hxy, (mul_le_mul_of_nonneg_right
        (hcv.trans (min_le_right _ _)) (Real.rpow_nonneg hδ.le _)).trans hMax⟩

/-- The angular family is required only up to the factorial series of
2059. This input precedes the choice N=ceil(AQ) and its δ bound. -/
def PolarInput (S : Set Medium) (F : Forward) (m : ℝ) : Prop :=
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ N : ℕ, 0 < N →
    ∃ p : Medium × Medium, (p.1 ∈ S ∧ p.2 ∈ S) ∧
      a * (N : ℝ) ^ (-m) ≤ energyError p.1 p.2 ∧
      ∀ K : ℝ, 2 ≤ K → ∀ k ∈ Set.Icc 1 K,
        mismatch F p.1 p.2 k ≤ C * ((1 + K) ^ ((7 : ℝ) / 2) * poissonTail (K / 4) N)

theorem paperTail_of_polar (hm : 5 ≤ m) (h : PolarInput S F m) : PaperTail S F m := by
  obtain ⟨C, a, hc, ha, hmode⟩ := h
  exact tail_from_modes (fun z : Medium × Medium => z.1 ∈ S ∧ z.2 ∈ S)
    (fun z => energyError z.1 z.2) (fun z => mismatch F z.1 z.2)
    (by linarith : 0 ≤ m) zero_lt_one (by norm_num : (1 : ℝ) < 2) hc ha hmode

/-- Input at the inner-circle stage, before extending competitors and
combining their exceptional sets at the observation circle. -/
def InnerMedia {U I T : Type*} [MeasurableSpace U] [MeasurableSpace I] [MeasurableSpace T]
    (ν₀ : Measure U) (ν : Measure I) (μ : Measure T) (S : Set Medium)
    (C₂ : Medium → ℝ) (τ : Medium → T → ℝ) (m : ℝ) : Prop :=
  InnerPhaseInput ν₀ ν μ (fun z : Medium × Medium => z.1 ∈ S ∧ z.2 ∈ S)
    (fun z => max (C₂ z.1) (C₂ z.2)) (fun z => energyError z.1 z.2)
    (fun z => uniformError z.1 z.2) (fun z => τ z.1) (fun z => τ z.2) m

/-- Theorem 1.2, sharp and sharpband. No lower samples or optimal
moduli occur among the assumptions. To instantiate this theorem one
still needs the analytic upper estimates, the polar family, the two
intermediate-amplitude estimates, and the inner geometric construction
with its observation inequality. D=C₀ and d=d₀ of the paper. -/
theorem sharp_from_constructions {U I T : Type*}
    [MeasurableSpace U] [MeasurableSpace I] [MeasurableSpace T]
    {ν₀ : Measure U} {ν : Measure I} {μ : Measure T} [IsFiniteMeasure μ]
    {C₂ : Medium → ℝ} {τ : Medium → T → ℝ} {p : Parameters m} {M W : ℝ}
    (hi : PaperInput S F m p) (hD : 0 < D) (hd : 0 < d)
    (hM : 0 < M) (hsup : ∀ a ∈ S, ∀ b ∈ S, energyError a b ≤ M * uniformError a b)
    (hpolar : PolarInput S F m) (hwaves : TwoPerturbations S F m D d)
    (hphase : InnerMedia ν₀ ν μ S C₂ τ m)
    (hW : 0 < W) (hopt : OpticalUpper μ S F C₂ τ W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K ^ (-d) →
      Moduli.Optimal S F energyError K δ D m (c / 3) p.bandCost p.A
        ((δ / K) ^ (m / (m + 1 / 2)) + δ ^ (m + 1 / 2)) ∧
      Moduli.Optimal S F uniformError K δ D m (c / 3) p.bandCost p.A
        ((δ / K) ^ (m / (m + 3 / 2)) + δ ^ m) := by
  have ht := paperTail_of_polar p.hm hpolar
  have hconc : PaperConcentration μ S C₂ τ m := by
    unfold PaperConcentration
    unfold InnerMedia at hphase
    exact concentrated_from_construction p.hm (extend_inner_phases hphase)
  obtain ⟨c, hc, hs⟩ := all_samples p.hm hd hD ht hM hsup hW hopt hconc hwaves
  exact ⟨c, hc, Moduli.sharp hi hD hd hc hs⟩

#print axioms paired_tail
#print axioms frequency_ceiling
#print axioms negligible_terms
#print axioms PerturbationFamily.weaken
#print axioms all_samples
#print axioms paperTail_of_polar
#print axioms sharp_from_constructions

end Helmholtz.Simple
end
