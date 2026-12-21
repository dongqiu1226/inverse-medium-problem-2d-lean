import Helmholtz.Data
import Helmholtz.Simple
import Helmholtz.SimpleRates
import Helmholtz.SimpleSharp

/-!
# Theorem 1.2 on the common observation model

All constants are fixed before choosing two media, a frequency, or the data
tolerance. The admissible class S and forward map F remain parameters.
PaperInput identifies precisely which estimates on S and F have yet to be
proved from the Helmholtz equation. In particular, the assertions below
do not assert that arbitrary forward maps obey increasing stability.
-/

noncomputable section
open Helmholtz.Data MeasureTheory
namespace Helmholtz.Simple

/-- The two lower cutoff thresholds are t₀ for data and K₀ for frequency.
The constants C, b, c, B occur in the conditional geometric estimates.
D is the threshold for switching to analytic continuation. -/
structure Parameters (m : ℝ) where
  C : ℝ
  b : ℝ
  c : ℝ
  B : ℝ
  K₀ : ℝ
  t₀ : ℝ
  A : ℝ
  D : ℝ
  a : ℝ
  N : ℕ
  hm : 5 ≤ m
  hC : 0 < C
  hb : 0 < b
  hc : 0 < c
  hB : 0 < B
  hK₀ : 2 ≤ K₀
  ht₀ : 0 < t₀
  ht₁ : t₀ ≤ 1
  hA : 0 < A
  hD : 1 ≤ D
  ha : 0 < a
  hN : m + 1 ≤ (N : ℝ)
  dominates : singleCost m C b B * (2 : ℝ) ^ m ≤ A

def Parameters.bandCost {m : ℝ} (p : Parameters m) : ℝ :=
  max (p.A * p.D ^ m) (p.A * ((p.N.factorial : ℝ) / p.a ^ p.N + 1))

theorem Parameters.bandCost_positive {m : ℝ} (p : Parameters m) : 0 < p.bandCost := by
  have hD : 0 < p.D := zero_lt_one.trans_le p.hD
  exact (mul_pos p.hA (Real.rpow_pos_of_pos hD m)).trans_le (le_max_left _ _)

/-- The first two fields are uniform a priori bounds scaled by the
thresholds. This avoids any small-data restriction in the final result.
The last field is the low-frequency estimate and the two cutoff tails
at 2022–2028, before balancing or absorbing the exponential. -/
structure PaperInput (S : Set Medium) (F : Forward) (m : ℝ) (p : Parameters m) : Prop where
  prior₂ : ∀ a ∈ S, ∀ b ∈ S,
    energyError a b ≤ p.A * min (p.t₀ ^ (m + 1 / 2)) (p.K₀ ^ (-m))
  priorMax : ∀ a ∈ S, ∀ b ∈ S,
    uniformError a b ≤ p.A * min (p.t₀ ^ m) (p.K₀ ^ (-m))
  continuous : ∀ a ∈ S, ∀ b ∈ S, ∀ K : ℝ, 2 ≤ K →
    ContinuousOn (mismatch F a b) (Data.band K)
  geometric : ∀ a ∈ S, ∀ b ∈ S, ∀ K : ℝ, p.K₀ < K → ∀ k ∈ Data.band K,
    mismatch F a b k < p.t₀ →
    ∃ H : ℝ, 0 ≤ H ∧
      (k⁻¹ ≤ mismatch F a b k →
        CoarseInput m k⁻¹ (mismatch F a b k) H (energyError a b) (uniformError a b) p.C) ∧
      (mismatch F a b k < k⁻¹ →
        FineInput m k⁻¹ (mismatch F a b k) H (energyError a b) (uniformError a b) p.C p.b p.c p.B)
  continued : ∀ a ∈ S, ∀ b ∈ S, ∀ K δ : ℝ, 2 ≤ K → 0 < δ → onMean F K δ a b →
    let Q := effectiveRadius K δ
    p.D * K ≤ Q → ∃ l z : ℝ, 0 ≤ l ∧ 0 ≤ z ∧
      l + z / Q ≤ p.A * Real.exp (-(p.a * Q)) ∧
      energyError a b ≤ l + p.A * Q ^ (-m) ∧
      uniformError a b ≤ z + p.A * Q ^ (-m)

variable {S : Set Medium} {F : Forward} {m K δ : ℝ} {p : Parameters m}

/-- Single-frequency stability with no restriction on the data size.
In particular, t > 1 takes the prior branch, as does any t ≥ t₀. -/
theorem paper_single (h : PaperInput S F m p) (hK : 2 ≤ K)
    {a b : Medium} (ha : a ∈ S) (hb : b ∈ S) {k : ℝ} (hk : k ∈ Data.band K)
    (hd : mismatch F a b k ≤ δ) :
    energyError a b ≤ p.A * psi2 m K δ K ∧
    uniformError a b ≤ p.A * psiInf m K δ K := by
  have hK₀ : 0 < K := by linarith
  have ht := mismatch_nonneg F a b k
  have hδ := ht.trans hd
  by_cases hprior : p.t₀ ≤ mismatch F a b k ∨ K ≤ p.K₀
  · exact prior_branch p.hm hK₀ hδ p.ht₀ p.hA.le
      (hprior.imp (fun hlt => hlt.trans hd) id) (h.prior₂ a ha b hb) (h.priorMax a ha b hb)
  have ht₀ : mismatch F a b k < p.t₀ := lt_of_not_ge fun he => hprior (Or.inl he)
  have hKbig : p.K₀ < K := lt_of_not_ge fun he => hprior (Or.inr he)
  obtain ⟨H, hH, hcoarse, hfine⟩ := h.geometric a ha b hb K hKbig k hk ht₀
  have hu := singlemain p.hm hK hk ht (ht₀.le.trans p.ht₁) hH
    (show 0 ≤ energyError a b from norm_nonneg _) (show 0 ≤ uniformError a b from norm_nonneg _)
    p.hC p.hb p.hc p.hB hcoarse hfine
  have h₂ : 0 ≤ psi2 m K (mismatch F a b k) K := by unfold psi2; positivity
  have hmax : 0 ≤ psiInf m K (mismatch F a b k) K := by unfold psiInf; positivity
  exact ⟨hu.1.trans (mul_le_mul p.dominates (psi2_mono p.hm hK₀ ht hd) h₂ p.hA.le),
    hu.2.trans (mul_le_mul p.dominates (psiInf_mono p.hm hK₀ ht hd) hmax p.hA.le)⟩

/-- The normalized mean in Data is defined by a set integral. The
interval-integral proof does not count either endpoint twice. -/
theorem paper_band (h : PaperInput S F m p) (hK : 2 ≤ K) (hδ : 0 < δ)
    {a b : Medium} (ha : a ∈ S) (hb : b ∈ S) (hd : onMean F K δ a b) :
    energyError a b ≤ p.bandCost * psi2 m K δ (effectiveRadius K δ) ∧
    uniformError a b ≤ p.bandCost * psiInf m K δ (effectiveRadius K δ) := by
  have hK₀ : 0 < K := by linarith
  have hmean : 2 / K * (∫ k in K / 2..K, mismatch F a b k) ≤ δ := by
    rw [intervalIntegral.integral_of_le (show K / 2 ≤ K by linarith), ← integral_Icc_eq_integral_Ioc]
    exact hd
  exact band p.hm hK (radius_budget hK₀ hδ).1 p.hD p.hA p.ha p.hN hδ.le
    (h.continuous a ha b hb K hK) (fun k _ => mismatch_nonneg F a b k) hmean
    (fun _ hk => paper_single h hK ha hb hk le_rfl) (h.continued a ha b hb K δ hK hδ hd)

/-- Lemma 5.8 as a lower witness on actual pairs in S. The frequency
range [1,K] contains the whole band for K ≥ 2. -/
def PaperTail (S : Set Medium) (F : Forward) (m : ℝ) : Prop :=
  TailGoal (fun q : Medium × Medium => q.1 ∈ S ∧ q.2 ∈ S)
    (fun q => energyError q.1 q.2) (fun q => mismatch F q.1 q.2) m 2 1

theorem tail_witness (h : PaperTail S F m) :
    ∃ c : ℝ, 0 < c ∧ ∀ K δ : ℝ, 2 ≤ K → 0 < δ → δ ≤ 1 →
      ∃ a ∈ S, ∃ b ∈ S, onSet F (Data.band K) δ a b ∧
        c * effectiveRadius K δ ^ (-m) ≤ energyError a b := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨c, hc, ?_⟩
  intro K δ hk hδ hδ₁
  obtain ⟨q, hq, hdata, hs⟩ := he K δ hk hδ hδ₁
  refine ⟨q.1, hq.1, q.2, hq.2, ?_, hs⟩
  intro k hki
  exact hdata k ⟨(show 1 ≤ K / 2 by linarith).trans hki.1, hki.2⟩

/-- Lemma 5.9 with the observation measure, C² contrast bound and
travel-time map supplied by the geometric model. -/
def PaperConcentration {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (S : Set Medium) (C₂ : Medium → ℝ) (τ : Medium → T → ℝ) (m : ℝ) : Prop :=
  ConcentratedGoal μ (fun q : Medium × Medium => q.1 ∈ S ∧ q.2 ∈ S)
    (fun q => max (C₂ q.1) (C₂ q.2)) (fun q => energyError q.1 q.2)
    (fun q => uniformError q.1 q.2) (fun q => τ q.1) (fun q => τ q.2) m

def Sample (S : Set Medium) (F : Forward) (J : Medium → Medium → ℝ)
    (K δ L : ℝ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, onSet F (Data.band K) δ a b ∧ L ≤ J a b

theorem Sample.weaken {J : Medium → Medium → ℝ} {x y : ℝ}
    (h : Sample S F J K δ y) (hxy : x ≤ y) : Sample S F J K δ x := by
  obtain ⟨a, ha, b, hb, hdata, hsize⟩ := h
  exact ⟨a, ha, b, hb, hdata, hxy.trans hsize⟩

/-- The pairs need not agree. This distinction is essential at 2161. -/
structure LowerSamples (S : Set Medium) (F : Forward) (J : Medium → Medium → ℝ)
    (m p q K δ c : ℝ) : Prop where
  first : Sample S F J K δ (c * (δ / K) ^ p)
  second : Sample S F J K δ (c * δ ^ q)
  tail : Sample S F J K δ (c * effectiveRadius K δ ^ (-m))

/-- The largest of three *different* witnesses suffices, with a uniform
factor 1/3. The conclusion is the common hypothesis needed by all three
definitions of the modulus of continuity. -/
theorem lower_witness {S : Set Medium} {F : Forward} {J : Medium → Medium → ℝ}
    {m p q K δ c : ℝ} (hc : 0 < c) (h : LowerSamples S F J m p q K δ c) :
    ∃ a ∈ S, ∃ b ∈ S, onSet F (Data.band K) δ a b ∧
      c / 3 * ((δ / K) ^ p + δ ^ q + effectiveRadius K δ ^ (-m)) ≤ J a b := by
  let x := (δ / K) ^ p
  let y := δ ^ q
  let z := effectiveRadius K δ ^ (-m)
  have hxy : Sample S F J K δ (c * max x y) := by
    rcases le_total x y with hle | hle
    · rw [max_eq_right hle]; exact h.second
    · rw [max_eq_left hle]; exact h.first
  have hmax : Sample S F J K δ (c * max (max x y) z) := by
    rcases le_total (max x y) z with hle | hle
    · rw [max_eq_right hle]; exact h.tail
    · rw [max_eq_left hle]; exact hxy
  have hx : x ≤ max (max x y) z := (le_max_left _ _).trans (le_max_left _ _)
  have hy : y ≤ max (max x y) z := (le_max_right _ _).trans (le_max_left _ _)
  have hz : z ≤ max (max x y) z := le_max_right _ _
  apply hmax.weaken
  change c / 3 * (x + y + z) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hx hc.le, mul_le_mul_of_nonneg_left hy hc.le,
    mul_le_mul_of_nonneg_left hz hc.le]

/-- If K ≤ δ^(-m), no concentrated pair is required. -/
theorem second_dominated {p q : ℝ} (hk : 0 < K) (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hsmall : K ≤ δ ^ (-m)) (hp : 0 ≤ p) (hq : (m + 1) * p ≤ q) :
    δ ^ q ≤ (δ / K) ^ p := by
  have h₁ : δ ^ (m + 1) ≤ δ / K := by
    rw [le_div_iff₀ hk]
    apply (mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hd.le (m + 1))).trans
    rw [← Real.rpow_add hd, show m + 1 + -m = 1 by ring, Real.rpow_one]
  have h₂ := Real.rpow_le_rpow (Real.rpow_nonneg hd.le _) h₁ hp
  rw [← Real.rpow_mul hd.le] at h₂
  exact (Real.rpow_le_rpow_of_exponent_ge hd hd₁ hq).trans h₂

theorem second_exponents (hm : 5 ≤ m) :
    (m + 1) * (m / (m + 1 / 2)) ≤ m + 1 / 2 ∧
    (m + 1) * (m / (m + 3 / 2)) ≤ m := by
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  · rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith only [hm]

/-- Glue for the three branches. In the exponentially small regime one
may reuse the angular example. For larger errors the concentration pair
is needed only after the frequency crosses the threshold in 2151. -/
theorem samples_of_regimes {J : Medium → Medium → ℝ} {p q c C₀ : ℝ}
    (hk : 0 < K) (hd : 0 < δ) (hd₁ : δ ≤ 1) (hc : 0 < c)
    (hp : 0 ≤ p) (hq : (m + 1) * p ≤ q)
    (htail : Sample S F J K δ (c * effectiveRadius K δ ^ (-m)))
    (htiny : δ < Real.exp (-(C₀ * K)) →
      (δ / K) ^ p ≤ effectiveRadius K δ ^ (-m) ∧ δ ^ q ≤ effectiveRadius K δ ^ (-m))
    (hosc : Real.exp (-(C₀ * K)) ≤ δ → Sample S F J K δ (c * (δ / K) ^ p))
    (hconc : Real.exp (-(C₀ * K)) ≤ δ → δ ^ (-m) ≤ K → Sample S F J K δ (c * δ ^ q)) :
    LowerSamples S F J m p q K δ c := by
  rcases lt_or_ge δ (Real.exp (-(C₀ * K))) with h | h
  · exact ⟨htail.weaken (mul_le_mul_of_nonneg_left (htiny h).1 hc.le),
      htail.weaken (mul_le_mul_of_nonneg_left (htiny h).2 hc.le), htail⟩
  · refine ⟨hosc h, ?_, htail⟩
    rcases le_total K (δ ^ (-m)) with hK | hK
    · exact (hosc h).weaken (mul_le_mul_of_nonneg_left
        (second_dominated hk hd hd₁ hK hp hq) hc.le)
    · exact hconc h hK

/-! ### Concentration witnesses in both norms, 2152–2159 -/

def clippedEnergy {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (τ : Medium → T → ℝ) (a b : Medium) (k : ℝ) :=
  ∫ x, (min 1 (k * |τ a x - τ b x|)) ^ 2 ∂μ

/-- A pointwise optical estimate as in 2071. The measure or the domain
can be restricted to the observed chords. -/
def OpticalUpper {T : Type*} [MeasurableSpace T] (μ : Measure T) (S : Set Medium)
    (F : Forward) (C₂ : Medium → ℝ) (τ : Medium → T → ℝ) (D : ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ k : ℝ, 1 ≤ k →
    Integrable (fun x => (min 1 (k * |τ a x - τ b x|)) ^ 2) μ ∧
    mismatch F a b k ≤ D *
      (Real.sqrt (clippedEnergy μ τ a b k) + max (C₂ a) (C₂ b) + k⁻¹)

def opticalCost (D A V : ℝ) := D * (Real.sqrt A + Real.sqrt V * A + A + 2)

theorem observation_bound {T : Type*} [MeasurableSpace T] {μ : Measure T}
    [IsFiniteMeasure μ] {τ : Medium → T → ℝ} {C₂ : Medium → ℝ} {a b : Medium}
    {D A h M k : ℝ} {E : Set T}
    (hK : 2 ≤ K) (hk : k ∈ Data.band K) (ha : a ∈ S) (hb : b ∈ S)
    (hD : 0 < D) (hA : 0 < A) (hh : 0 < h)
    (hopt : OpticalUpper μ S F C₂ τ D)
    (hC : max (C₂ a) (C₂ b) ≤ A * h ^ (m - 2))
    (he : μ E ≤ ENNReal.ofReal (A * h ^ 2))
    (ht : ∀ x ∉ E, |τ a x - τ b x| ≤ A * h ^ M) :
    mismatch F a b k ≤ opticalCost D A (μ.real Set.univ) *
      (h + K * h ^ M + h ^ (m - 2) + K⁻¹) := by
  have hk₁ : 1 ≤ k := by linarith [hk.1]
  have hk₀ : 0 < k := by linarith
  have hK₀ : 0 < K := by linarith
  let V := μ.real Set.univ
  let U := Real.sqrt A + Real.sqrt V * A + A + 2
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨hi, hu⟩ := hopt a ha b hb k hk₁
  have henergy : clippedEnergy μ τ a b k ≤ A * h ^ 2 + V * (k * (A * h ^ M)) ^ 2 :=
    concentrated_optical_energy (w := fun x => τ a x - τ b x) hk₀.le
      (by positivity) he ht hi
  have hs : Real.sqrt (clippedEnergy μ τ a b k) ≤
      Real.sqrt A * h + Real.sqrt V * A * (k * h ^ M) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, henergy.trans ?_⟩
    have hp : A * h ^ 2 = (Real.sqrt A * h) ^ 2 := by rw [mul_pow, Real.sq_sqrt hA.le]
    have hq : V * (k * (A * h ^ M)) ^ 2 = (Real.sqrt V * A * (k * h ^ M)) ^ 2 := by
      rw [mul_pow (Real.sqrt V * A), mul_pow (Real.sqrt V), Real.sq_sqrt hv]
      ring
    rw [hp, hq]
    nlinarith only [show 0 ≤ Real.sqrt A * h * (Real.sqrt V * A * (k * h ^ M)) by positivity]
  have hr : k⁻¹ ≤ 2 * K⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hk₀ hK₀]
    linarith only [hk.1]
  have h₁ : Real.sqrt A ≤ U := by
    unfold U; linarith [show 0 ≤ Real.sqrt V * A by positivity]
  have h₂ : Real.sqrt V * A ≤ U := by unfold U; linarith [Real.sqrt_nonneg A]
  have h₃ : A ≤ U := by
    unfold U; linarith [Real.sqrt_nonneg A, show 0 ≤ Real.sqrt V * A by positivity]
  have h₄ : 2 ≤ U := by
    unfold U; linarith [Real.sqrt_nonneg A, show 0 ≤ Real.sqrt V * A by positivity]
  have h₅ := mul_le_mul h₂ (mul_le_mul_of_nonneg_right hk.2 (Real.rpow_nonneg hh.le M))
    (by positivity) hU
  apply hu.trans
  change _ ≤ D * U * _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD.le
  linarith only [hs, hC, hr, h₅, mul_le_mul_of_nonneg_right h₁ hh.le,
    mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hh.le (m - 2)),
    mul_le_mul_of_nonneg_right h₄ (inv_nonneg.mpr hK₀.le)]

/-- One and the same pair gives the concentrated lower witness in both
norms. The threshold δ₀ and the two lower constants are independent of
K and δ.  We choose M = d + 2. -/
theorem concentration_witness {T : Type*} [MeasurableSpace T] {μ : Measure T}
    [IsFiniteMeasure μ] {τ : Medium → T → ℝ} {C₂ : Medium → ℝ} {d D : ℝ}
    (hm : 5 ≤ m) (hd : 0 < d) (hD : 0 < D)
    (hconc : PaperConcentration μ S C₂ τ m) (hopt : OpticalUpper μ S F C₂ τ D) :
    ∃ c₂ cMax δ₀ : ℝ, 0 < c₂ ∧ 0 < cMax ∧ 0 < δ₀ ∧
    ∀ K δ : ℝ, 2 ≤ K → 0 < δ → δ < δ₀ → δ ^ (-m) ≤ K → K ≤ δ ^ (-d) →
      ∃ a ∈ S, ∃ b ∈ S, onSet F (Data.band K) δ a b ∧
        c₂ * δ ^ (m + 1 / 2) ≤ energyError a b ∧ cMax * δ ^ m ≤ uniformError a b := by
  obtain ⟨c, A, h₀, hc, hA, hh₀, build⟩ := hconc (d + 2) (by linarith)
  let C := opticalCost D A (μ.real Set.univ)
  have hC : 0 < C := by unfold C opticalCost; positivity
  let r := min 1 (1 / (2 * C))
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hcr : C * r ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp (show r ≤ 1 / (2 * C) from min_le_right _ _)
    linarith only [h]
  refine ⟨c * r ^ (m + 1 / 2), c * r ^ m, min h₀ (min 1 (1 / (6 * C))),
    by positivity, by positivity, by positivity, ?_⟩
  intro K δ hK hδ hδ₀ hlo hhi
  have hδ₁ : δ ≤ 1 := hδ₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht : 6 * C * δ ≤ 1 := by
    have h : δ ≤ 1 / (6 * C) := hδ₀.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h
  have hh := mul_pos hr hδ
  have hhδ := mul_le_of_le_one_left hδ.le hr₁
  obtain ⟨q, hadm, hC₂, hz, hx, E, he, hw⟩ :=
    build (r * δ) hh (hhδ.trans_lt (hδ₀.trans_le (min_le_left _ _)))
  refine ⟨q.1, hadm.1, q.2, hadm.2, ?_, ?_, ?_⟩
  · intro k hk
    have hobs := observation_bound (m := m) (M := d + 2) (a := q.1) (b := q.2)
      hK hk hadm.1 hadm.2 hD hA hh hopt hC₂ he hw
    exact hobs.trans (optical_tolerance hm hd le_rfl hδ hδ₁ (by linarith) hC hh hhδ
      hlo hhi (by linarith only [mul_le_mul_of_nonneg_right hcr hδ.le]) ht)
  · rw [mul_assoc, ← Real.mul_rpow hr.le hδ.le]
    exact hx
  · rw [mul_assoc, ← Real.mul_rpow hr.le hδ.le]
    exact hz

/-- If δ ≤ exp(-C₀ K), both data powers are eventually bounded by
the radius term. The lower bound on C₀ K states an explicit threshold.
It follows from the elementary comparison Q ≤ D * (-log δ). -/
theorem tiny_rates {p q C₀ D : ℝ} {N : ℕ} (hm : 5 ≤ m) (hK : 2 ≤ K)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hp : 0 < p) (hpq : p ≤ q) (hc : 0 < C₀)
    (hsmall : δ ≤ Real.exp (-(C₀ * K)))
    (hD : C₀⁻¹ + 1 + Real.log (Real.exp 1 + 1) ≤ D)
    (hN : m + 1 ≤ (N : ℝ)) (hlarge : 1 ≤ C₀ * K)
    (hthreshold : (N.factorial : ℝ) / p ^ N * D ^ m ≤ C₀ * K) :
    (δ / K) ^ p ≤ effectiveRadius K δ ^ (-m) ∧
      δ ^ q ≤ effectiveRadius K δ ^ (-m) := by
  let z := -Real.log δ
  let Q := effectiveRadius K δ
  have hk : 0 < K := by linarith
  have hz : C₀ * K ≤ z := by
    have h := Real.log_le_log hδ hsmall
    rw [Real.log_exp] at h
    unfold z
    linarith only [h]
  have hz₁ := hlarge.trans hz
  have hz₀ := zero_lt_one.trans_le hz₁
  have hQ : 0 < Q := hk.trans_le (radius_budget hk hδ).1
  have hl : 0 ≤ Real.log (Real.exp 1 + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Real.exp_pos 1).le)
  have hD₀ : 0 < D := by linarith only [hD, hl, inv_pos.mpr hc]
  have hKz : K ≤ C₀⁻¹ * z := by
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hz
  have hL : errorBudget δ ≤ Real.log (Real.exp 1 + 1) + z := by
    have h₁ : Real.exp 1 + 1 / δ ≤ (Real.exp 1 + 1) * (1 / δ) := by
      rw [add_mul, one_mul]
      exact add_le_add (le_mul_of_one_le_right (Real.exp_pos 1).le
        ((le_div_iff₀ hδ).mpr (by rw [one_mul]; exact hδ₁))) le_rfl
    have h := Real.log_le_log (by positivity) h₁
    rw [Real.log_mul (by positivity) (by positivity), one_div, Real.log_inv] at h
    simpa only [errorBudget,one_div,z] using h
  have hL₀ : 0 ≤ errorBudget δ := Real.log_nonneg
    ((Real.one_le_exp_iff.mpr zero_le_one).trans (le_add_of_nonneg_right (by positivity)))
  have hQz : Q ≤ D * z := by
    have hu := div_le_self hL₀ (logScale_one hk hL₀)
    unfold Q effectiveRadius
    linarith only [hu, hL, hKz, le_mul_of_one_le_right hl hz₁,
      mul_le_mul_of_nonneg_right hD hz₀.le]
  have he : δ ^ p ≤ Q ^ (-m) := by
    have h₁ := exponential_tail hz₁ hp hN
    have heq : Real.exp (-(p * z)) = δ ^ p := by
      rw [Real.rpow_def_of_pos hδ]
      unfold z
      congr 1
      ring
    rw [heq, Real.rpow_neg hz₀.le, ← div_eq_mul_inv, le_div_iff₀
        (Real.rpow_pos_of_pos hz₀ _)] at h₁
    have h₂ := Real.rpow_le_rpow hQ.le hQz (show 0 ≤ m by linarith)
    rw [Real.mul_rpow hD₀.le hz₀.le] at h₂
    rw [Real.rpow_neg hQ.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hQ _)]
    apply (mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hδ.le p)).trans
    apply (mul_le_mul_iff_of_pos_left hz₀).mp
    rw [mul_one]
    exact (show z * (δ ^ p * (D ^ m * z ^ m)) = z * δ ^ p * z ^ m * D ^ m by ring).trans_le
      ((mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hD₀.le _)).trans (hthreshold.trans hz))
  exact ⟨(Real.rpow_le_rpow (by positivity) (div_le_self hδ.le (by linarith : 1 ≤ K)) hp.le).trans he,
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ hpq).trans he⟩

/-- The two Born/geometric estimates of 2117–2147. Only a small
amplitude and an explicit lower threshold for N are required. -/
def PerturbationFamily (S : Set Medium) (F : Forward) (J : Medium → Medium → ℝ)
    (m j K δ N c : ℝ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, c * N ^ (-m) ≤ J a b ∧
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A + B ≤ 1 ∧
      2 * A + 2 * C * N ^ (-(1 : ℝ) / 2) ≤ 1 ∧
      ∀ k ∈ Data.band K,
      (K ≤ N ^ ((m + j + 1) / 2) →
        mismatch F a b k ≤ A * δ + B * (K ^ ((5 : ℝ) / 2) * N ^ (-2 * m - 2 * j))) ∧
      (N ^ ((m + j + 1) / 2) < K →
        mismatch F a b k ≤ A * δ + C * (K * N ^ (2 - 2 * m)) + A * N ^ (2 - m) + C * K⁻¹)

/-- Produce the first lower witness. If N>K/8 use the tail family.
Otherwise the two estimates are used on opposite sides of the crossover
K=N^((m+1+j)/2). -/
theorem oscillatory_witness {J : Medium → Medium → ℝ} {j c cTail D : ℝ}
    (hm : 5 ≤ m) (hj₀ : 0 ≤ j) (hj : j ≤ 1) (hδ : 0 < δ) (hK : δ ≤ K) (hc : 0 < c)
    (hD : 0 < D) (hq : effectiveRadius K δ ≤ D * K)
    (hct : c * (8 * D) ^ m ≤ cTail)
    (htail : Sample S F J K δ (cTail * effectiveRadius K δ ^ (-m)))
    (hfamily : perturbationScale m j K δ ≤ K / 8 →
      PerturbationFamily S F J m j K δ (perturbationScale m j K δ) c) :
    Sample S F J K δ (c * (δ / K) ^ (m / (m + 1 / 2 + j))) := by
  let N := perturbationScale m j K δ
  have hK₀ := hδ.trans_le hK
  have hQ := hK₀.trans_le (radius_budget hK₀ hδ).1
  obtain ⟨hN, hid, hδid⟩ := perturbation_identities hm hj₀ hδ hK
  have hn : 0 < N := zero_lt_one.trans_le hN
  rw [← hid]
  rcases le_or_gt N (K / 8) with h | h
  · obtain ⟨a, ha, b, hb, hsize, A, B, C, hA, hB, hC, hAB, hAC, hdata⟩ := hfamily h
    refine ⟨a, ha, b, hb, ?_, hsize⟩
    intro k hk
    exact perturbed_data hN hK₀ hm hj₀ hj hA hB hC hAB hAC hδid.symm
      (hdata k hk).1 (hdata k hk).2
  · apply htail.weaken
    have ht : effectiveRadius K δ ≤ 8 * D * N := by
      exact hq.trans ((mul_le_mul_of_nonneg_left (show K ≤ 8 * N by linarith) hD.le).trans_eq
        (by ring))
    have hu := Real.rpow_le_rpow hQ.le ht (show 0 ≤ m by linarith)
    rw [Real.mul_rpow (by positivity) hn.le] at hu
    change c * N ^ (-m) ≤ _
    rw [Real.rpow_neg hn.le, Real.rpow_neg hQ.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hQ _)]
    apply (mul_le_mul_of_nonneg_left hu hc.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hct (Real.rpow_nonneg hn.le _)

#print axioms Parameters.bandCost_positive
#print axioms paper_single
#print axioms paper_band
#print axioms tail_witness
#print axioms Sample.weaken
#print axioms lower_witness
#print axioms second_dominated
#print axioms second_exponents
#print axioms samples_of_regimes
#print axioms observation_bound
#print axioms concentration_witness
#print axioms tiny_rates
#print axioms oscillatory_witness

end Helmholtz.Simple
end
