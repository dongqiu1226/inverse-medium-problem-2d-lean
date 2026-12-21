import Mathlib
import Helmholtz.Continuation

/-!
# From analytic continuation to the weighted Fourier ball

This module proves the implication of lines 695–706 to lines 673–679
in source/main.tex, and combines it with the small-data argument.
The analytic input in the statement consists of the entire profiles,
their circle and real-band estimates and their value at frequency zero.
The data error is integrated over the prescribed band. We identify
the Euclidean plane with ℂ and use its standard volume measure.
-/

noncomputable section
namespace Helmholtz.Continuation

open MeasureTheory Metric
open Helmholtz2D.Radius

/-- Larger angular cutoffs only change the cost by a fixed factor.
This is the P_K(M) comparison in line 725. -/
theorem price_dilate {K m n b : ℝ} (hk : 0 < K) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hb : 1 ≤ b) (hmn : m ≤ b * n) :
    price K m ≤ b * (1 + Real.log b) * price K n := by
  let L := Real.log (Real.exp 1 + n / K)
  have hL : 1 ≤ L := denom_one hk hn
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hb0 := Real.log_nonneg hb
  have hlog : Real.log (Real.exp 1 + m / K) ≤ (1 + Real.log b) * L := by
    calc
      _ ≤ Real.log (b * (Real.exp 1 + n / K)) := by
        apply Real.log_le_log (by positivity)
        rw [mul_add, ← mul_div_assoc]
        exact add_le_add (le_mul_of_one_le_left (Real.exp_pos 1).le hb)
          (div_le_div_of_nonneg_right hmn hk.le)
      _ = Real.log b + L := Real.log_mul hb'.ne' (by positivity)
      _ ≤ _ := by nlinarith only [le_mul_of_one_le_right hb0 hL]
  calc
    price K m ≤ m * ((1 + Real.log b) * L) :=
      mul_le_mul_of_nonneg_left hlog hm
    _ ≤ b * n * ((1 + Real.log b) * L) :=
      mul_le_mul_of_nonneg_right hmn
        (mul_nonneg (by positivity) (zero_le_one.trans hL))
    _ = _ := by unfold price L; ring

/-- Line 723. Quantitative choice of the lower cutoff.
This also ensures that N is a nonzero natural number even for K < 1. -/
def onset (K₀ G : ℝ) : ℝ :=
  max 16 (max (1 / K₀) (1 + Real.exp (G + 1)))

theorem onset_properties {K₀ K G n : ℝ} (h₀ : 0 < K₀) (hk : K₀ ≤ K)
    (hn : onset K₀ G * K ≤ n) :
    1 ≤ n ∧ 16 * K ≤ n ∧ K < n ∧ K / (n - K) ≤ Real.exp (-(G + 1)) := by
  have hk' := h₀.trans_le hk
  have h16 : 16 * K ≤ n :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hk'.le).trans hn
  have hratio : 1 / K₀ ≤ onset K₀ G :=
    (le_max_left _ _).trans (le_max_right _ _)
  have he : 1 + Real.exp (G + 1) ≤ onset K₀ G :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hn1 : 1 ≤ n := by
    calc
      (1 : ℝ) = (1 / K₀) * K₀ := (div_mul_cancel₀ _ h₀.ne').symm
      _ ≤ (1 / K₀) * K := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hratio hk'.le).trans hn
  have hkn : K < n := by linarith only [hk', h16]
  refine ⟨hn1, h16, hkn, ?_⟩
  have hdiff : Real.exp (G+1) * K ≤ n - K := by
    linarith only [(mul_le_mul_of_nonneg_right he hk'.le).trans hn]
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (sub_pos.mpr hkn) (Real.exp_pos _)]
  linarith only [hdiff]

/-- Lines 718–723. Cancel the exponential growth on the large circle. -/
theorem circle_decay {K G : ℝ} {N : ℕ}
    (hk : 0 ≤ K) (hn : K < (N : ℝ)) (hG : 0 ≤ G)
    (hq : K / ((N : ℝ) - K) ≤ Real.exp (-(G + 1))) :
    (K / ((N : ℝ) - K)) ^ (N + 1) * Real.exp (G * N) ≤ Real.exp (-(N : ℝ)) := by
  calc
    _ ≤ Real.exp (-(G + 1)) ^ (N + 1) * Real.exp (G * N) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg hk (sub_nonneg.mpr hn.le)) hq _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
      linarith only [hG]

/-- Cost of the interpolation weights in units of N. -/
def weightRate (α : ℝ) := 8 / (1 - α)

/-- Line 715, for the exact interval width chosen in line 708. -/
theorem interpolation_spacing {α K n : ℝ} (ha : α < 1) (hK : 0 < K) (hn : 1 ≤ n) :
    ∃ ρ : ℝ, 0 < ρ ∧ 2 * (n + 1) * ρ = K - α * K ∧
      2 * (K / ρ) ≤ weightRate α * n := by
  have hd : 0 < K - α * K := by nlinarith only [mul_lt_mul_of_pos_right ha hK]
  have hn' : 0 < n + 1 := by linarith
  have hα : 0 < 1 - α := sub_pos.mpr ha
  let ρ := (K - α * K) / (2 * (n + 1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ, hρ, mul_div_cancel₀ _ (by positivity), ?_⟩
  calc
    _ = (4 * (n + 1)) / (1 - α) := by
      unfold ρ
      field_simp <;> ring
    _ ≤ _ := by
      rw [weightRate, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hα.le

/-- M = ⌈AN⌉ is chosen to absorb the sampling loss. -/
def multiplier (L σ : ℝ) := 1 + (L + 1) / σ

def dilation (L σ : ℝ) := multiplier L σ + 1

def dataRate (L σ G : ℝ) :=
  L + G * (dilation L σ * (1 + Real.log (dilation L σ))) + 4

/-- Lines 724–725. The same integer M yields the cost bound and
the approximation decay. -/
theorem choose_angular {L σ G K n : ℝ} (hL : 0 ≤ L) (hσpos : 0 < σ)
    (hG : 0 ≤ G) (hK : 0 < K) (hn : 1 ≤ n) :
    ∃ M : ℕ, n ≤ (M : ℝ) ∧
      L * n - σ * M ≤ -n ∧
      L * n + G * price K M + 4 * n ≤ dataRate L σ G * price K n := by
  let A := multiplier L σ
  let b := dilation L σ
  have ha : 1 ≤ A := le_add_of_nonneg_right (div_nonneg (by linarith) hσpos.le)
  have hb : 1 ≤ b := by change 1 ≤ A + 1; linarith
  have hn0 := zero_le_one.trans hn
  let M := ⌈A * n⌉₊
  have hm : A * n ≤ (M : ℝ) := Nat.le_ceil _
  have hm' : (M : ℝ) ≤ b * n := by
    have hup : (M : ℝ) < A * n + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans ha) hn0)
    change (M : ℝ) ≤ (A + 1) * n
    linarith only [hup, hn]
  have hnm := (le_mul_of_one_le_left hn0 ha).trans hm
  refine ⟨M, hnm, ?_, ?_⟩
  · have hA : σ * A = σ + L + 1 := by
      unfold A multiplier
      field_simp <;> ring
    have hx := mul_le_mul_of_nonneg_left hm hσpos.le
    rw [← mul_assoc, hA] at hx
    nlinarith only [hx, mul_nonneg hσpos.le hn0]
  · have hpn : n ≤ price K n := le_mul_of_one_le_right hn0 (denom_one hK hn0)
    have hp := price_dilate hK (Nat.cast_nonneg M) hn0 hb hm'
    change _ ≤ (L + G * (b * (1 + Real.log b)) + 4) * price K n
    linarith only [mul_le_mul_of_nonneg_left hp hG,
      mul_le_mul_of_nonneg_left hpn hL, hpn]

#print axioms price_dilate
#print axioms onset_properties
#print axioms circle_decay
#print axioms interpolation_spacing
#print axioms choose_angular

/-- Lines 724–730. Three exponential costs are absorbed separately.
The first is the observed term, the next two are the real and contour
errors. The natural cutoff contributes the factor 2(N+1). -/
theorem combine_exponents
    {n u v w c θ b δ Y : ℝ} (hn : 1 ≤ n) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (hY : 0 ≤ Y) (hdata : u + v + 4 * n ≤ c)
    (happrox : u + w ≤ -n) (hcont : θ ≤ Real.exp (-n)) :
    Real.exp u * (b * Real.exp v * (2 * (n+1) * δ) + b * Real.exp w * Y) +
      b * θ * Y ≤ b * (Real.exp c * δ + 2 * Real.exp (-n) * Y) := by
  have hm : 2 * (n+1) ≤ Real.exp (4*n) := by
    linarith only [hn, Real.add_one_le_exp (4*n)]
  have hd : Real.exp u * Real.exp v * (2 * (n+1)) ≤ Real.exp c := by
    calc
      _ ≤ Real.exp u * Real.exp v * Real.exp (4*n) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; exact hdata
  have he : Real.exp u * Real.exp w ≤ Real.exp (-n) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    exact happrox
  have h := add_le_add (mul_le_mul_of_nonneg_right hd hδ)
    (add_le_add (mul_le_mul_of_nonneg_right he hY) (mul_le_mul_of_nonneg_right hcont hY))
  linarith only [mul_le_mul_of_nonneg_left h hb]

/-- Only the analytic inputs in lines 687–706. The factor of 2π is
retained. The definition requires both estimates at all applicable
frequencies, without assuming any conclusion at low spatial frequency. -/
structure Profiles (F : ℂ → ℂ → ℂ) (f : ℂ → ℂ) (e : ℝ → ℝ)
    (α K Y C G σ : ℝ) : Prop where
  entire : ∀ ξ, Differentiable ℂ (F ξ)
  atZero : ∀ ξ, F ξ 0 = (2 * Real.pi : ℂ) * f ξ
  circle : ∀ (ξ : ℂ) (N : ℕ), 1 ≤ (N : ℝ) → ∀ z : ℂ, ‖z‖ = (N : ℝ) →
    ‖F ξ z‖ ≤ C * Real.exp (7 * ‖ξ‖) * Real.exp (G * N) * Y
  band : ∀ (ξ : ℂ) (M : ℕ), 1 ≤ (M : ℝ) → 16 * K ≤ (M : ℝ) →
    ∀ t ∈ Set.Icc (α * K) K, ‖F ξ t‖ ≤
      C * Real.exp (7 * ‖ξ‖) * Real.exp (G * price K M) * e t +
      C * Real.exp (7 * ‖ξ‖) * Real.exp (-(σ * M)) * Y

/-- The a priori nonnegativity of the average data discrepancy. -/
theorem bandMean_nonneg {α K : ℝ} (ha : α < 1) (hk : 0 < K)
    {e : ℝ → ℝ} (he0 : ∀ t, 0 ≤ e t) :
    0 ≤ bandMean e (α * K) K := by
  have h : α * K < K := by linarith only [mul_lt_mul_of_pos_right ha hk]
  exact div_nonneg (integral_nonneg he0) (sub_nonneg.mpr h.le)

/-- Line 728. The pointwise Fourier estimate is now deduced from the
two bounds on an entire profile, with constants independent of K and ξ. -/
theorem fourier_pointwise
    {F : ℂ → ℂ → ℂ} {f : ℂ → ℂ} {e : ℝ → ℝ} {α K₀ K Y C G σ : ℝ}
    (ha₀ : 0 < α) (ha : α < 1) (hk₀ : 0 < K₀) (hk : K₀ ≤ K)
    (hy : 0 ≤ Y) (hc : 0 ≤ C) (hg : 0 ≤ G) (hσ : 0 < σ)
    (he : IntegrableOn e (Set.Icc (α * K) K)) (he0 : ∀ t, 0 ≤ e t)
    (h : Profiles F f e α K Y C G σ)
    {N : ℕ} (hn : onset K₀ G * K ≤ (N : ℝ)) (ξ : ℂ) :
    ‖f ξ‖ ≤ C * Real.exp (7 * ‖ξ‖) *
      (Real.exp (dataRate (weightRate α) σ G * price K N) *
        bandMean e (α * K) K + 2 * Real.exp (-(N : ℝ)) * Y) := by
  have hk' := hk₀.trans_le hk
  have hαK : α * K < K := by linarith only [mul_lt_mul_of_pos_right ha hk']
  have hw : 0 ≤ weightRate α := div_nonneg (by norm_num) (sub_nonneg.mpr ha.le)
  have hδ := bandMean_nonneg ha hk' he0
  obtain ⟨hn1, hn16, hkn, hq⟩ := onset_properties hk₀ hk hn
  obtain ⟨ρ, hρ, hlen, hr⟩ := interpolation_spacing ha hk' hn1
  obtain ⟨M, hm, hmerr, hmprice⟩ := choose_angular hw hσ hg hk' hn1
  let b := C * Real.exp (7 * ‖ξ‖)
  have hb : 0 ≤ b := mul_nonneg hc (Real.exp_pos _).le
  have hpi : ‖f ξ‖ ≤ ‖F ξ 0‖ := by
    rw [h.atZero, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  have hraw := continuation_from_band N (mul_pos ha₀ hk') hαK hkn hρ hlen he he0
    (mul_nonneg hb (Real.exp_pos (G * price K M)).le) (h.entire ξ)
    (h.band ξ M (hn1.trans hm) (hn16.trans hm)) (h.circle ξ N hn1)
  have hdata : 2 * (K / ρ) + G * price K M + 4 * (N : ℝ) ≤
      dataRate (weightRate α) σ G * price K N := by linarith only [hr, hmprice]
  have happ : 2 * (K / ρ) + -(σ * M) ≤ -(N : ℝ) := by linarith only [hr, hmerr]
  have herr := circle_decay hk'.le hkn hg hq
  refine hpi.trans (hraw.trans ?_)
  refine le_trans (le_of_eq ?_) (combine_exponents hn1 hb hδ hy hdata happ herr)
  unfold b
  ring

#print axioms combine_exponents
#print axioms bandMean_nonneg
#print axioms fourier_pointwise

/-- The energy density and square-root ball norm in lines 666–671 for
r = 1/2. Here f denotes the already transformed medium difference. -/
def halfEnergy (f : ℂ → ℂ) (ξ : ℂ) : ℝ :=
  Real.sqrt (1 + ‖ξ‖ ^ 2) * ‖f ξ‖ ^ 2

def halfBall (f : ℂ → ℂ) (R : ℝ) :=
  Real.sqrt (∫ ξ in closedBall (0 : ℂ) R, halfEnergy f ξ)

theorem halfEnergy_integrable (f : ℂ → ℂ) (hf : Continuous f) (R : ℝ) :
    IntegrableOn (halfEnergy f) (closedBall (0 : ℂ) R) := by
  have h : Continuous (halfEnergy f) := by unfold halfEnergy; fun_prop
  exact h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- Monotonicity required by the final passage to the floor cutoff. -/
theorem halfBall_mono {f : ℂ → ℂ} (hf : Continuous f) : Monotone (halfBall f) := by
  intro r R hr
  apply Real.sqrt_le_sqrt
  refine setIntegral_mono_set (halfEnergy_integrable f hf R) ?_ ?_
  · exact Filter.Eventually.of_forall fun ξ =>
      mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg ‖f ξ‖)
  · exact Filter.Eventually.of_forall fun _ hξ => closedBall_subset_closedBall hr hξ

/-- Lines 731–732. Integrate with the true planar disk volume and the
Sobolev weight. The polynomial cost is bounded by √π R (1+R). -/
theorem halfBall_bound {f : ℂ → ℂ} (hf : Continuous f) {R B : ℝ}
    (hr : 0 ≤ R) (hb : 0 ≤ B) (h : ∀ ξ : ℂ, ‖ξ‖ ≤ R → ‖f ξ‖ ≤ B) :
    halfBall f R ≤ Real.sqrt Real.pi * R * (1 + R) * B := by
  have hvol : volume.real (closedBall (0 : ℂ) R) = R ^ 2 * Real.pi := by
    rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr] <;> simp
  have hconst : IntegrableOn (fun _ : ℂ => ((1 + R) * B) ^ 2) (closedBall 0 R) :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  unfold halfBall
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∫ _ξ in closedBall (0 : ℂ) R, ((1 + R) * B) ^ 2 := by
      refine setIntegral_mono_on (halfEnergy_integrable f hf R) hconst
        measurableSet_closedBall ?_
      intro ξ hξ
      have hξ' : ‖ξ‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hξ
      have hw : Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ (1 + R) ^ 2 := by
        calc
          _ ≤ 1 + R := Real.sqrt_le_iff.mpr ⟨by positivity, by
            nlinarith only [hr, pow_le_pow_left₀ (norm_nonneg _) hξ' 2]⟩
          _ ≤ _ := by nlinarith only [hr, sq_nonneg R]
      rw [mul_pow]
      exact mul_le_mul hw (pow_le_pow_left₀ (norm_nonneg _) (h ξ hξ') 2)
        (sq_nonneg _) (sq_nonneg _)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, hvol]
      simp only [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      ring

/-- Replace the polynomial cost by exp(2R). Including the spatial growth
exp(7R), the total loss is exp(9R), uniform down to R = 0. -/
theorem halfBall_exponential {f : ℂ → ℂ} (hf : Continuous f) {R C B : ℝ}
    (hr : 0 ≤ R) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (h : ∀ ξ : ℂ, ‖f ξ‖ ≤ C * Real.exp (7 * ‖ξ‖) * B) :
    halfBall f R ≤ Real.sqrt Real.pi * C * Real.exp (9 * R) * B := by
  have hsup (ξ : ℂ) (hξ : ‖ξ‖ ≤ R) : ‖f ξ‖ ≤ C * Real.exp (7 * R) * B :=
    (h ξ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hξ])) hc) hb)
  have h1 : 1 + R ≤ Real.exp R := by linarith only [Real.add_one_le_exp R]
  have h2 : R ≤ Real.exp R := by linarith only [h1]
  have hp : R * (1 + R) ≤ Real.exp R * Real.exp R :=
    mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
  calc
    _ ≤ _ := halfBall_bound hf hr (by positivity : 0 ≤ C * Real.exp (7 * R) * B) hsup
    _ = R * (1 + R) * (Real.sqrt Real.pi * C * Real.exp (7 * R) * B) := by ring
    _ ≤ Real.exp R * Real.exp R * (Real.sqrt Real.pi * C * Real.exp (7 * R) * B) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by
      rw [show 9 * R = R + R + 7 * R by ring, Real.exp_add, Real.exp_add]
      ring

/-- A single constant suffices outside and inside the data exponential. -/
def ballCost (C D : ℝ) : ℝ :=
  1 + max (2 * (Real.sqrt Real.pi * C)) (D + 1)

theorem ballCost_pos {C : ℝ} (hc : 0 ≤ C) (D : ℝ) : 0 < ballCost C D := by
  have h : 0 ≤ 2 * (Real.sqrt Real.pi * C) := by positivity
  exact add_pos_of_pos_of_nonneg zero_lt_one (h.trans (le_max_left _ _))

/-- Line 731. Choose c = 1/16. The same constant controls the radius
of the recovered disk and the rate in the negative exponential. -/
theorem absorb_ball_cost {C D n p δ Y : ℝ} (hc : 0 ≤ C) (hn : 0 ≤ n)
    (hp : n ≤ p) (hδ : 0 ≤ δ) (hy : 0 ≤ Y) :
    Real.sqrt Real.pi * C * Real.exp (9 * ((1/16) * n)) *
      (Real.exp (D * p) * δ + 2 * Real.exp (-n) * Y) ≤
    ballCost C D * (Real.exp (ballCost C D * p) * δ + Real.exp (-((1/16) * n)) * Y) := by
  let A := Real.sqrt Real.pi * C
  let B := ballCost C D
  let r := (1/16) * n
  have ha : 0 ≤ A := by unfold A; positivity
  have ha2 : 2 * A ≤ B := by
    change 2 * A ≤ 1 + max (2 * A) (D + 1)
    linarith only [le_max_left (2 * A) (D + 1)]
  have ha1 : A ≤ B := by linarith only [ha, ha2]
  have hb := ha.trans ha1
  have hd : D + 1 ≤ B := by
    change D + 1 ≤ 1 + max (2 * A) (D + 1)
    linarith only [le_max_right (2 * A) (D + 1)]
  have he : 9*r + D*p ≤ B*p := by
    unfold r
    linarith only [hn, hp, mul_le_mul_of_nonneg_right hd (hn.trans hp)]
  have ht : 9*r + -n ≤ -r := by unfold r; linarith
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul ha1 (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hb) hδ
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul ha2 (Real.exp_le_exp.mpr ht) (Real.exp_pos _).le hb) hy
  rw [Real.exp_add] at h1 h2
  change A * Real.exp (9 * r) * (Real.exp (D * p) * δ + 2 * Real.exp (-n) * Y) ≤
    B * (Real.exp (B * p) * δ + Real.exp (-r) * Y)
  linarith only [h1, h2]

#print axioms halfEnergy_integrable
#print axioms halfBall_mono
#print axioms halfBall_bound
#print axioms halfBall_exponential
#print axioms ballCost_pos
#print axioms absorb_ball_cost

/-- Proposition 3.3, lines 673–679. The hypothesis Profiles is precisely
the earlier analytic input. There is no assumed interpolation, polynomial
absorption, pointwise estimate at zero, or Fourier-ball estimate. -/
theorem fourier_ball
    {F : ℂ → ℂ → ℂ} {f : ℂ → ℂ} {e : ℝ → ℝ} {α K₀ K Y C G σ : ℝ}
    (ha₀ : 0 < α) (ha : α < 1) (hk₀ : 0 < K₀) (hk : K₀ ≤ K)
    (hy : 0 ≤ Y) (hc : 0 ≤ C) (hg : 0 ≤ G) (hσ : 0 < σ)
    (hf : Continuous f)
    (he : IntegrableOn e (Set.Icc (α * K) K)) (he0 : ∀ t, 0 ≤ e t)
    (h : Profiles F f e α K Y C G σ) :
    FourierBallBound (halfBall f) K (bandMean e (α * K) K) Y
      (onset K₀ G) (ballCost C (dataRate (weightRate α) σ G)) (1/16) := by
  intro N hn
  have hδ := bandMean_nonneg ha (hk₀.trans_le hk) he0
  have hp : (N : ℝ) ≤ price K N :=
    le_mul_of_one_le_right (Nat.cast_nonneg N)
      (denom_one (hk₀.trans_le hk) (Nat.cast_nonneg N))
  have hpt := fourier_pointwise ha₀ ha hk₀ hk hy hc hg hσ he he0 h hn
  have hnonneg : 0 ≤ Real.exp (dataRate (weightRate α) σ G * price K N) *
      bandMean e (α * K) K + 2 * Real.exp (-(N : ℝ)) * Y := by positivity
  exact (halfBall_exponential hf (by positivity : 0 ≤ (1/16 : ℝ) * N) hc hnonneg hpt).trans
    (absorb_ball_cost hc (Nat.cast_nonneg N) hp hδ hy)

/-- Corollary 3.1 from the original analytic inputs, with uniformity over
all profiles and all frequencies on the stated range. -/
theorem small_from_profiles {α K₀ Y₀ C G σ : ℝ}
    (ha₀ : 0 < α) (ha : α < 1) (hk₀ : 0 < K₀)
    (hy₀ : 0 ≤ Y₀) (hc : 0 ≤ C) (hg : 0 ≤ G) (hσ : 0 < σ) :
    ∃ B d d' A : ℝ, 1 < B ∧ 0 < d ∧ 0 < d' ∧ 0 < A ∧
      ∀ (K δ Y : ℝ) (e : ℝ → ℝ) (f : ℂ → ℂ) (F : ℂ → ℂ → ℂ),
      K₀ ≤ K → 0 < δ → 0 ≤ Y → Y ≤ Y₀ → Continuous f →
      IntegrableOn e (Set.Icc (α * K) K) → (∀ t, 0 ≤ e t) →
      bandMean e (α * K) K ≤ δ →
      Profiles F f e α K Y C G σ → B * K ≤ radius K δ →
      halfBall f (2 * d * radius K δ) ≤ A * Real.exp (-(d' * radius K δ)) := by
  have hstart : 0 ≤ onset K₀ G := (by norm_num : (0 : ℝ) ≤ 16).trans (le_max_left _ _)
  obtain ⟨B, d, d', A, hB, hd, hd', hA, hsmall⟩ :=
    corollary_small hk₀ hstart (ballCost_pos hc (dataRate (weightRate α) σ G))
      (by norm_num : (0 : ℝ) < 1/16) hy₀
  refine ⟨B, d, d', A, hB, hd, hd', hA, ?_⟩
  intro K δ Y e f F hk hδ hy hyy hf he he0 hmean hprof hbig
  exact hsmall K δ _ Y (halfBall f) hk hδ hmean hyy
    (fun _ _ _ hle => halfBall_mono hf hle)
    (fourier_ball ha₀ ha hk₀ hk hy hc hg hσ hf he he0 hprof) hbig

/-- The paper's interaction profile before division by 2π. -/
def interaction (q : ℂ → ℂ) (U V : ℂ → ℂ → ℂ → ℂ) (ξ z : ℂ) : ℂ :=
  ∫ x in ball (0 : ℂ) 1, q x * U ξ z x * V ξ z x

/-- The concrete product version of Proposition 3.3. The value at zero
is *derived* from the two prescribed harmonic traces. The three analytic
hypotheses are precisely those still needed from lines 687–706. -/
theorem fourier_ball_from_products
    {q : ℂ → ℂ} {U V : ℂ → ℂ → ℂ → ℂ} {e : ℝ → ℝ}
    {α K₀ K Y C G σ : ℝ}
    (ha₀ : 0 < α) (ha : α < 1) (hk₀ : 0 < K₀) (hk : K₀ ≤ K)
    (hy : 0 ≤ Y) (hc : 0 ≤ C) (hg : 0 ≤ G) (hσ : 0 < σ)
    (hf : Continuous (angularFourier q))
    (he : IntegrableOn e (Set.Icc (α * K) K)) (he0 : ∀ t, 0 ≤ e t)
    (hu : ∀ ξ, SameDisk (U ξ 0) (H₁ ξ)) (hv : ∀ ξ, SameDisk (V ξ 0) (H₂ ξ))
    (holo : ∀ ξ, Differentiable ℂ (interaction q U V ξ))
    (circle : ∀ (ξ : ℂ) (N : ℕ), 1 ≤ (N : ℝ) → ∀ z : ℂ, ‖z‖ = (N : ℝ) →
      ‖interaction q U V ξ z‖ ≤ C * Real.exp (7 * ‖ξ‖) * Real.exp (G * N) * Y)
    (band : ∀ (ξ : ℂ) (M : ℕ), 1 ≤ (M : ℝ) → 16 * K ≤ (M : ℝ) →
      ∀ t ∈ Set.Icc (α * K) K, ‖interaction q U V ξ t‖ ≤
        C * Real.exp (7 * ‖ξ‖) * Real.exp (G * price K M) * e t +
        C * Real.exp (7 * ‖ξ‖) * Real.exp (-(σ * M)) * Y) :
    FourierBallBound (halfBall (angularFourier q)) K (bandMean e (α * K) K) Y
      (onset K₀ G) (ballCost C (dataRate (weightRate α) σ G)) (1/16) := by
  refine fourier_ball (F := interaction q U V) ha₀ ha hk₀ hk hy hc hg hσ hf he he0
    ⟨holo, ?_, circle, band⟩
  exact fun ξ => zero_frequency q (U ξ) (V ξ) ξ (hu ξ) (hv ξ)

#print axioms fourier_ball
#print axioms small_from_profiles
#print axioms fourier_ball_from_products

end Helmholtz.Continuation
end
