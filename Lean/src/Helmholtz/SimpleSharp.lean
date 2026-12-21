import Mathlib

/-!
# Quantitative lower-bound constructions for Theorem 1.2

Lines 2037–2064 and 2082–2167, and Appendix B.  The type P indexes
*ordered pairs* of media. The predicates and observables below are
parameters, so the existence of an actual Helmholtz medium still requires
the indicated analytic constructions. Weights, quantifiers in the
frequency variable, the exceptional sets, and all powers are explicit.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Helmholtz.Simple

/-! ### Selection rule and factorial tail in Lemma 5.8 -/

/-- Rotation of the contrast by π/N reverses its sign. -/
theorem cosine_antisymmetry (θ : ℝ) {N : ℕ} (hN : 0 < N) :
    Real.cos ((N : ℝ) * (θ + Real.pi / N)) = -Real.cos ((N : ℝ) * θ) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  rw [mul_add, mul_div_cancel₀ _ hn, Real.cos_add_pi]

/-- Covariance under simultaneous rotation is the only input.
Nonzero coefficients have j+l equal to an odd multiple of N. -/
theorem rotation_selection {N : ℕ} (hN : 0 < N) {j l : ℤ} {a : ℂ}
    (ha : a ≠ 0)
    (hrot : Complex.exp ((((j + l : ℤ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I) * a = -a) :
    ∃ z : ℤ, j + l = (2 * z + 1) * (N : ℤ) := by
  let x : ℝ := ((j + l : ℤ) : ℝ) * Real.pi / (N : ℝ)
  have he : Complex.exp ((x : ℂ) * Complex.I) = -1 := by
    apply mul_right_cancel₀ ha
    rw [neg_one_mul]
    exact hrot
  have hx : Real.cos x = -1 := by
    simpa only [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] using
      congrArg Complex.re he
  have hc : Real.cos (x - Real.pi) = 1 := by rw [Real.cos_sub_pi, hx, neg_neg]
  obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).mp hc
  have ht : x = (2 * (z : ℝ) + 1) * Real.pi := by linarith only [hz]
  have hn : 0 < (N : ℝ) := by positivity
  have hreal : ((j + l : ℤ) : ℝ) = (2 * (z : ℝ) + 1) * (N : ℝ) := by
    apply mul_right_cancel₀ Real.pi_pos.ne'
    exact ((div_eq_iff hn.ne').mp ht).trans (by ring)
  exact ⟨z, by exact_mod_cast hreal⟩

theorem angular_gap {j l : ℤ} {N : ℕ} (h : ∃ z : ℤ, j + l = (2 * z + 1) * (N : ℤ)) :
    (N : ℤ) ≤ |j| + |l| := by
  obtain ⟨z, hz⟩ := h
  have ho : (1 : ℤ) ≤ |2 * z + 1| := by
    rcases le_total 0 z with h | h
    · exact (show 1 ≤ 2 * z + 1 by omega).trans (le_abs_self _)
    · by_cases hz₀ : z = 0
      · simp [hz₀]
      · exact (show 1 ≤ -(2 * z + 1) by omega).trans (neg_le_abs _)
  apply le_trans _ (abs_add_le j l)
  rw [hz, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
  exact le_mul_of_one_le_left (Int.natCast_nonneg N) ho

/-- The factorial inequality cited at line 2062 follows from positivity
of the exponential series, independently of Stirling asymptotics. -/
theorem factorial_lower (n : ℕ) : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  rw [div_le_iff₀ (by positivity)] at h
  rw [div_pow, Real.exp_one_pow, div_le_iff₀ (by positivity), mul_comm (n.factorial : ℝ)]
  exact h

def poissonTail (x : ℝ) (N : ℕ) :=
  ∑' i : ℕ, x ^ (i + N) / ((i + N).factorial : ℝ)

/-- Exponential tilting proves the full infinite tail estimate directly,
without replacing the sum by an unproved geometric remainder. -/
theorem tilted_tail {x τ : ℝ} (hx : 0 ≤ x) (ht : 1 ≤ τ) (N : ℕ) :
    τ ^ N * poissonTail x N ≤ Real.exp (τ * x) := by
  have ht₀ : 0 < τ := zero_lt_one.trans_le ht
  have hf : Summable (fun i : ℕ => x ^ (i + N) / ((i + N).factorial : ℝ)) :=
    (summable_nat_add_iff N).mpr (Real.summable_pow_div_factorial x)
  have hg := Real.summable_pow_div_factorial (τ * x)
  unfold poissonTail
  rw [← hf.tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine Summable.tsum_le_tsum_of_inj (fun i => i + N)
    (fun _ _ h => Nat.add_right_cancel h) ?_ ?_ (hf.mul_left _) hg
  · intro i _
    positivity
  · intro i
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (Nat.le_add_left N i))
      (show 0 ≤ x ^ (i + N) / ((i + N).factorial : ℝ) by positivity)).trans_eq
      (by rw [← mul_div_assoc])

/-- Explicit c = 1/4 after absorbing the polynomial prefactor from 2059. -/
theorem angular_tail {K : ℝ} {N : ℕ} (hk : 0 < K)
    (hne : Real.exp 1 * K ≤ (N : ℝ)) (hn : 14 * K ≤ (N : ℝ)) :
    (1 + K) ^ ((7 : ℝ) / 2) * poissonTail (K / 4) N ≤
      Real.exp (-((N : ℝ) * Real.log (Real.exp 1 + (N : ℝ) / K) / 4)) := by
  let τ := Real.exp 1 + (N : ℝ) / K
  have he : Real.exp 1 ≤ τ := le_add_of_nonneg_right (by positivity)
  have ht : 1 ≤ τ := (Real.one_le_exp_iff.mpr zero_le_one).trans he
  have hp : 0 < τ := zero_lt_one.trans_le ht
  have hlog : 1 ≤ Real.log τ := (Real.le_log_iff_exp_le hp).mpr he
  have h₁ : τ * (K / 4) ≤ (N : ℝ) / 2 := by
    calc
      _ = (Real.exp 1 * K + (N : ℝ)) / 4 := by
        unfold τ
        field_simp
        <;> ring
      _ ≤ _ := by linarith only [hne]
  have h₂ : Real.log (1 + K) * (7 / 2) ≤ (N : ℝ) / 4 := by
    linarith only [hn, Real.log_le_sub_one_of_pos (show 0 < 1 + K by positivity)]
  have h₃ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (N : ℝ) by positivity)
  have htlt := tilted_tail (show (0 : ℝ) ≤ K / 4 by positivity) ht N
  have hdiv := (le_div_iff₀ (pow_pos hp N)).mpr ((mul_comm _ _).trans_le htlt)
  apply (mul_le_mul_of_nonneg_left hdiv
    (Real.rpow_nonneg (show 0 ≤ 1 + K by positivity) ((7 : ℝ) / 2))).trans
  have hpow : τ ^ N = Real.exp ((N : ℝ) * Real.log τ) := by
    rw [Real.exp_nat_mul, Real.exp_log hp]
  rw [hpow, Real.rpow_def_of_pos (by positivity), ← Real.exp_sub, ← Real.exp_add,
    Real.exp_le_exp]
  change _ ≤ -((N : ℝ) * Real.log τ / 4)
  linarith only [h₁, h₂, h₃]

/-! ### The cutoff for the lower bound, line 2063 -/

def logScale (K x : ℝ) := Real.log (Real.exp 1 + x / K)
def errorBudget (δ : ℝ) := Real.log (Real.exp 1 + 1 / δ)
def effectiveRadius (K δ : ℝ) := K + errorBudget δ / logScale K (errorBudget δ)

theorem logScale_one {K x : ℝ} (hk : 0 < K) (hx : 0 ≤ x) : 1 ≤ logScale K x :=
  (Real.le_log_iff_exp_le (by positivity : 0 < Real.exp 1 + x / K)).mpr
    (le_add_of_nonneg_right (div_nonneg hx hk.le))

theorem radius_budget {K δ : ℝ} (hk : 0 < K) (hd : 0 < δ) :
    K ≤ effectiveRadius K δ ∧
    errorBudget δ ≤ 2 * effectiveRadius K δ * logScale K (effectiveRadius K δ) := by
  let L := errorBudget δ
  let d := logScale K L
  let Q := effectiveRadius K δ
  have hL : 1 ≤ L :=
    (Real.le_log_iff_exp_le (by positivity : 0 < Real.exp 1 + 1 / δ)).mpr
      (le_add_of_nonneg_right (by positivity))
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hd₁ : 1 ≤ d := logScale_one hk hL₀.le
  have hd₀ := zero_lt_one.trans_le hd₁
  have hQ : K ≤ Q := le_add_of_nonneg_right (div_nonneg hL₀.le hd₀.le)
  have hQ₀ := hk.trans_le hQ
  have hlog : Real.log d ≤ d / 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < d / 2 by positivity)
    rw [Real.log_div hd₀.ne' (by norm_num)] at h
    linarith only [h, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hratio : L / K ≤ d * (Q / K) := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hk]
    change L ≤ d * (K + L / d)
    rw [mul_add, mul_div_cancel₀ _ hd₀.ne']
    exact le_add_of_nonneg_left (mul_nonneg hd₀.le hk.le)
  have hcomp : Real.exp 1 + L / K ≤ d * (Real.exp 1 + Q / K) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (Real.exp_pos 1).le hd₁) hratio
  have ht := Real.log_le_log (by positivity) hcomp
  rw [Real.log_mul hd₀.ne' (by positivity)] at ht
  change d ≤ Real.log d + logScale K Q at ht
  have h : d ≤ 2 * logScale K Q := by linarith only [ht, hlog]
  refine ⟨hQ, ?_⟩
  calc
    L ≤ d * Q := by
      change L ≤ d * (K + L / d)
      rw [mul_add, mul_div_cancel₀ _ hd₀.ne']
      exact le_add_of_nonneg_left (mul_nonneg hd₀.le hk.le)
    _ ≤ 2 * logScale K Q * Q := mul_le_mul_of_nonneg_right h hQ₀.le
    _ = _ := by ring

theorem tail_tolerance {K δ C A : ℝ} {N : ℕ}
    (hk : 0 < K) (hd : 0 < δ) (hc : 0 < C) (ha : 1 ≤ A)
    (hC : 8 * (1 + max 0 (Real.log C)) ≤ A) (hn : A * effectiveRadius K δ ≤ (N : ℝ)) :
    C * Real.exp (-((N : ℝ) * logScale K N / 4)) ≤ δ := by
  let Q := effectiveRadius K δ
  let L := errorBudget δ
  have hL : 1 ≤ L :=
    (Real.le_log_iff_exp_le (by positivity : 0 < Real.exp 1 + 1 / δ)).mpr
      (le_add_of_nonneg_right (by positivity))
  have hq₀ : 0 < Q := hk.trans_le (radius_budget hk hd).1
  have hq : Q ≤ (N : ℝ) := (le_mul_of_one_le_left hq₀.le ha).trans hn
  have hl : logScale K Q ≤ logScale K N :=
    Real.log_le_log (by positivity : 0 < Real.exp 1 + Q / K)
      (add_le_add le_rfl (div_le_div_of_nonneg_right hq hk.le))
  have hh : A * L ≤ 2 * (N : ℝ) * logScale K N := by
    calc
      _ ≤ A * (2 * Q * logScale K Q) :=
        mul_le_mul_of_nonneg_left (radius_budget hk hd).2 (zero_le_one.trans ha)
      _ = 2 * (A * Q) * logScale K Q := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) hl
        (zero_le_one.trans (logScale_one hk hq₀.le)) (by positivity)
  have hδ : -Real.log δ ≤ L := by
    have h := Real.log_le_log (show 0 < 1 / δ by positivity)
      (show 1 / δ ≤ Real.exp 1 + 1 / δ from le_add_of_nonneg_left (Real.exp_pos 1).le)
    rw [one_div, Real.log_inv] at h
    simpa only [L, errorBudget, one_div] using h
  have hLog : Real.log C ≤ max 0 (Real.log C) * L :=
    (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) hL)
  rw [← Real.log_le_log_iff (by positivity) hd, Real.log_mul hc.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  linarith only [hh, hδ, hLog, mul_le_mul_of_nonneg_right hC (zero_le_one.trans hL)]

/-- Lemma 5.8 expressed on the class of pairs. The predicate adm includes
the regularity, bounds and nontrapping conditions appropriate to s.
The error is imposed at every k of the nonempty observation interval. -/
def TailGoal {P : Type*} (adm : P → Prop) (size : P → ℝ) (err : P → ℝ → ℝ)
    (s K₀ k₀ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K δ : ℝ, K₀ ≤ K → 0 < δ → δ ≤ 1 →
    ∃ p : P, adm p ∧ (∀ k ∈ Set.Icc k₀ K, err p k ≤ δ) ∧
      c * effectiveRadius K δ ^ (-s) ≤ size p

/-- The analytic input is the family of polar perturbations from 2046
and their far-field sum before its final estimate at 2059.
The integer N and the lower constant are chosen inside the proof. -/
theorem tail_from_modes {P : Type*} (adm : P → Prop) (size : P → ℝ) (err : P → ℝ → ℝ)
    {s K₀ k₀ C a : ℝ} (hs : 0 ≤ s) (hk₀ : 0 < k₀) (hK₀ : k₀ < K₀)
    (hc : 0 < C) (ha : 0 < a)
    (modes : ∀ N : ℕ, 0 < N → ∃ p : P, adm p ∧ a * (N : ℝ) ^ (-s) ≤ size p ∧
      ∀ K : ℝ, K₀ ≤ K → ∀ k ∈ Set.Icc k₀ K,
        err p k ≤ C * ((1 + K) ^ ((7 : ℝ) / 2) * poissonTail (K / 4) N)) :
    TailGoal adm size err s K₀ k₀ := by
  let A := max (max 14 (Real.exp 1)) (8 * (1 + max 0 (Real.log C)))
  have hA : 14 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hE : Real.exp 1 ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA₀ : 0 < A := by linarith
  have hKp := hk₀.trans hK₀
  refine ⟨a * (A + 1 / K₀) ^ (-s), by positivity, ?_⟩
  intro K δ hK hd _
  have hk := hKp.trans_le hK
  let Q := effectiveRadius K δ
  let N := ⌈A * Q⌉₊
  have hq : K ≤ Q := (radius_budget hk hd).1
  have hq₀ := hk.trans_le hq
  have hN : A * Q ≤ (N : ℝ) := Nat.le_ceil _
  have hn := (mul_pos hA₀ hq₀).trans_le hN
  obtain ⟨p, hp, hsize, herr⟩ := modes N (by exact_mod_cast hn)
  refine ⟨p, hp, ?_, ?_⟩
  · intro k hki
    have h₁ := (mul_le_mul hE hq hk.le hA₀.le).trans hN
    have h₂ := (mul_le_mul hA hq hk.le hA₀.le).trans hN
    exact (herr K hK k hki).trans
      ((mul_le_mul_of_nonneg_left (angular_tail hk h₁ h₂) hc.le).trans
        (tail_tolerance hk hd hc (by linarith : 1 ≤ A) (le_max_right _ _) hN))
  · have h₁ : 1 ≤ 1 / K₀ * Q := by
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ hKp).mpr (by rw [one_mul]; exact hK.trans hq)
    have h₂ : (N : ℝ) ≤ (A + 1 / K₀) * Q := by
      have hceil : (N : ℝ) < A * Q + 1 := Nat.ceil_lt_add_one (by positivity)
      rw [add_mul]
      linarith only [hceil, h₁]
    apply le_trans _ hsize
    rw [mul_assoc, ← Real.mul_rpow (by positivity) hq₀.le, Real.rpow_neg_eq_inv_rpow,
      Real.rpow_neg_eq_inv_rpow]
    apply mul_le_mul_of_nonneg_left _ ha.le
    exact Real.rpow_le_rpow (by positivity) (inv_anti₀ hn h₂) hs

/-! ### Concentrated travel times in Lemma 5.9 -/

/-- The algebra of the phase transformations in 3035–3041 only needs
a group with an involutive conjugation. It does not rely on commutativity. -/
theorem phase_transform {G : Type*} [Group G] (bar : G ≃* G) (A B C : G)
    (hB : bar B = A) (hC : bar C = B * C * B⁻¹) (hsq : C * C = A * B) :
    let S := C * B⁻¹
    bar S = S⁻¹ ∧ S = A * S⁻¹ * B⁻¹ ∧ S = B⁻¹ * S⁻¹ * A := by
  dsimp only
  have ha : A = C * C * B⁻¹ := by rw [hsq]; group
  rw [map_mul, map_inv, hB, hC, ha]
  exact ⟨by group, by group, by group⟩

/-- Opposite one-sided Fourier supports and equality at the current
order force an angularly constant coefficient, 3063–3067. -/
theorem constant_mode {f g : ℤ → ℂ}
    (hpos : ∀ i, i < 0 → f i = 0) (hneg : ∀ i, 0 < i → g i = 0)
    (he : ∀ i, f i = g i) : ∀ i, i ≠ 0 → f i = 0 ∧ g i = 0 := by
  intro i hi
  rcases lt_or_gt_of_ne hi with h | h
  · exact ⟨hpos i h, (he i).symm.trans (hpos i h)⟩
  · exact ⟨(he i).trans (hneg i h), hneg i h⟩

/-- Exponent bookkeeping across projection and differentiation,
3090–3100 and 3164–3167. -/
theorem formal_orders {j m l : ℝ} (hm : 5 ≤ m) (hj : 2 ≤ j) :
    let a := m - 5 / 2
    m - l + ((j - 1) * a + l) - 1 / 2 = j * a + 2 ∧
    2 * a + 1 = 2 * m - 4 ∧
    2 * m - 6 ≤ j * (a - 1) + 1 ∧ m - 1 ≤ 2 * m - 6 := by
  dsimp only
  exact ⟨by ring, by ring, by
    nlinarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ m - 5 / 2 - 1 by linarith)],
    by linarith⟩

/-- The construction error h^(2m-4) is smaller than both h^m and
h^(m+1/2). The same threshold for h handles both sizes. -/
theorem concentrated_size {m j h A C V : ℝ}
    (hm : 5 ≤ m) (hj : j ≤ 1 / 2) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hC : 0 ≤ C) (hsmall : C * h ^ ((1 : ℝ) / 2) ≤ A / 2)
    (hmain : A * h ^ (m + j) - C * h ^ (2 * m - 4) ≤ V) :
    A / 2 * h ^ (m + j) ≤ V := by
  have hp : h ^ (2 * m - 4) ≤ h ^ ((1 : ℝ) / 2) * h ^ (m + j) := by
    rw [← Real.rpow_add hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh₁ (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hp hC
  have h₂ := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hh.le (m + j))
  linarith only [hmain, h₁, h₂]

/-- Formal statement with the support and regularity class encoded by adm.
E is an exceptional set of ordered endpoints with the stated area. -/
def ConcentratedGoal {P S : Type*} [MeasurableSpace S] (μ : Measure S)
    (adm : P → Prop) (C₂ X Z : P → ℝ) (τ₁ τ₂ : P → S → ℝ) (m : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∃ p : P, adm p ∧
      C₂ p ≤ C * h ^ (m - 2) ∧ c * h ^ m ≤ Z p ∧ c * h ^ (m + 1 / 2) ≤ X p ∧
      ∃ E : Set S, μ E ≤ ENNReal.ofReal (C * h ^ 2) ∧
        ∀ x ∉ E, |τ₁ p x - τ₂ p x| ≤ C * h ^ M

/-- Output required of the inner phase construction and the two geodesic
extension maps. Each competitor gives just one directed inequality. -/
def PhaseConstruction {P S : Type*} [MeasurableSpace S] (μ : Measure S)
    (adm : P → Prop) (C₂ X Z : P → ℝ) (τ₁ τ₂ : P → S → ℝ) (m : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ A C h₀ : ℝ, 0 < A ∧ 0 < C ∧ 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∃ p : P, adm p ∧ C₂ p ≤ C * h ^ (m - 2) ∧
      A * h ^ m - C * h ^ (2 * m - 4) ≤ Z p ∧
      A * h ^ (m + 1 / 2) - C * h ^ (2 * m - 4) ≤ X p ∧
      ∃ E₁ E₂ : Set S, μ E₁ ≤ ENNReal.ofReal (C * h ^ 2) ∧
        μ E₂ ≤ ENNReal.ofReal (C * h ^ 2) ∧
        (∀ x ∉ E₁, τ₁ p x ≤ τ₂ p x + C * h ^ M + C * h ^ (M + 1)) ∧
        (∀ x ∉ E₂, τ₂ p x ≤ τ₁ p x + C * h ^ M + C * h ^ (M + 1))

/-- Combine the two size estimates of 3126–3129 and transport the
exceptional measure bounds and both competitors of 3221–3231. -/
theorem concentrated_from_construction {P S : Type*} [MeasurableSpace S] {μ : Measure S}
    {adm : P → Prop} {C₂ X Z : P → ℝ} {τ₁ τ₂ : P → S → ℝ} {m : ℝ}
    (hm : 5 ≤ m) (hp : PhaseConstruction μ adm C₂ X Z τ₁ τ₂ m) :
    ConcentratedGoal μ adm C₂ X Z τ₁ τ₂ m := by
  intro M hM
  obtain ⟨A, C, h₀, hA, hC, hh₀, hbuild⟩ := hp M hM
  let T := A / 2 / C
  have hT : 0 < T := by unfold T; positivity
  refine ⟨A / 2, 2 * C, min h₀ (min 1 (T ^ 2)), by positivity, by positivity, by positivity, ?_⟩
  intro h hh hh'
  have hh₁ : h ≤ 1 := hh'.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhT : h ≤ T ^ 2 := hh'.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : C * h ^ ((1 : ℝ) / 2) ≤ A / 2 := by
    have hq := Real.rpow_le_rpow hh.le hhT (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_natCast_mul hT.le,
      show (↑(2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hq
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp hq
  obtain ⟨p, hadm, h₂, hz, hx, E₁, E₂, he₁, he₂, ht₁, ht₂⟩ :=
    hbuild h hh (hh'.trans_le (min_le_left _ _))
  refine ⟨p, hadm, h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    ?_, concentrated_size hm le_rfl hh hh₁ hC.le hsmall hx,
    E₁ ∪ E₂, ?_, ?_⟩
  · simpa only [add_zero] using concentrated_size hm (j := 0) (by norm_num)
      hh hh₁ hC.le hsmall (V := Z p) (by simpa only [add_zero] using hz)
  · apply (measure_union_le E₁ E₂).trans
    apply (add_le_add he₁ he₂).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show C * h ^ 2 + C * h ^ 2 = 2 * C * h ^ 2 by ring]
  · intro x hn
    have h₁ := ht₁ x (fun hmem => hn (Or.inl hmem))
    have h₂' := ht₂ x (fun hmem => hn (Or.inr hmem))
    have hb := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh hh₁ (show M ≤ M + 1 by linarith)) hC.le
    exact abs_le.mpr ⟨by linarith only [h₂', hb], by linarith only [h₁, hb]⟩

/-- A square-integral version of 2154–2156.  The exceptional set itself
need not be measurable. Taking its measurable hull preserves the area.
The integrability assumption concerns only the clipped phase. -/
theorem concentrated_optical_energy {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] {E : Set S} {k A H : ℝ} {w : S → ℝ}
    (hk : 0 ≤ k) (hA : 0 ≤ A) (he : μ E ≤ ENNReal.ofReal A)
    (hw : ∀ x ∉ E, |w x| ≤ H)
    (hi : Integrable (fun x => (min 1 (k * |w x|)) ^ 2) μ) :
    (∫ x, (min 1 (k * |w x|)) ^ 2 ∂μ) ≤ A + μ.real Set.univ * (k * H) ^ 2 := by
  let F := toMeasurable μ E
  have hF : MeasurableSet F := measurableSet_toMeasurable μ E
  have hμ : μ.real F ≤ A := by
    rw [measureReal_def, show μ F = μ E from measure_toMeasurable E]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hA)
  have h₁ : Integrable (F.indicator (fun _ : S => (1 : ℝ))) μ :=
    (integrable_const _).indicator hF
  have h₂ : Integrable (fun _ : S => (k * H) ^ 2) μ := integrable_const _
  calc
    _ ≤ ∫ x, F.indicator (fun _ : S => (1 : ℝ)) x + (k * H) ^ 2 ∂μ := by
      refine integral_mono hi (h₁.add h₂) ?_
      intro x
      change min 1 (k * |w x|) ^ 2 ≤ F.indicator (fun _ : S => (1 : ℝ)) x + (k * H) ^ 2
      have hn : 0 ≤ min 1 (k * |w x|) :=
        le_min zero_le_one (mul_nonneg hk (abs_nonneg _))
      by_cases hx : x ∈ F
      · rw [Set.indicator_of_mem hx]
        exact (pow_le_one₀ hn (min_le_left _ _)).trans (le_add_of_nonneg_right (sq_nonneg _))
      · rw [Set.indicator_of_notMem hx, zero_add]
        exact pow_le_pow_left₀ hn ((min_le_right _ _).trans
          (mul_le_mul_of_nonneg_left (hw x (fun hx' => hx (subset_toMeasurable μ E hx'))) hk)) 2
    _ ≤ _ := by
      rw [integral_add h₁ h₂, integral_indicator_const _ hF, integral_const, smul_eq_mul,
        smul_eq_mul, mul_one]
      exact add_le_add hμ le_rfl

/-- After the optical estimate, all three unwanted terms are uniformly
absorbed. The assumption d+2 ≤ M is an allowed choice in 2153 with d=1/d₀.
The explicit restriction on δ replaces the small-o notation in 2158. -/
theorem optical_tolerance {m M d δ K h C : ℝ} (hm : 5 ≤ m) (hd : 0 < d) (hM : d + 2 ≤ M)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hk : 0 < K) (hc : 0 < C) (hh : 0 < h) (hhd : h ≤ δ)
    (hKlo : δ ^ (-m) ≤ K) (hKhi : K ≤ δ ^ (-d))
    (hsmall : C * h ≤ δ / 2) (htiny : 6 * C * δ ≤ 1) :
    C * (h + K * h ^ M + h ^ (m - 2) + K⁻¹) ≤ δ := by
  have h₁ : K * h ^ M ≤ δ ^ 2 := by
    apply (mul_le_mul hKhi (Real.rpow_le_rpow hh.le hhd (by linarith))
      (by positivity) (by positivity)).trans
    rw [← Real.rpow_add hδ, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by push_cast; linarith)
  have h₂ : h ^ (m - 2) ≤ δ ^ 2 := by
    apply (Real.rpow_le_rpow hh.le hhd (show 0 ≤ m - 2 by linarith)).trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by push_cast; linarith)
  have h₃ : K⁻¹ ≤ δ ^ 2 := by
    have hi := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hδ _) hKlo
    rw [one_div, one_div, Real.rpow_neg hδ.le, inv_inv] at hi
    apply hi.trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by push_cast; linarith)
  linarith only [hsmall, mul_le_mul_of_nonneg_right htiny hδ.le,
    mul_le_mul_of_nonneg_left h₁ hc.le, mul_le_mul_of_nonneg_left h₂ hc.le,
    mul_le_mul_of_nonneg_left h₃ hc.le]

/-! ### Transport from the inner disk, 3171–3231 -/

/-- The two-chart Jacobian is bounded by h² times a fixed constant.
The set F may have finite area without having bounded support.  E is
the excluded set of inner chords and f extends them to the outer circle. -/
theorem cone_area {U T S : Type*} [MeasurableSpace U] [MeasurableSpace T]
    [MeasurableSpace S] {«λ₀» : Measure U} {ν : Measure T} {μ : Measure S}
    {F : Set U} {E : Set T} {f : T → S} {V J D h : ℝ}
    (hV : 0 ≤ V) (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (harea : «λ₀» F ≤ ENNReal.ofReal V)
    (hchart : ν E ≤ ENNReal.ofReal (J * h ^ 2) * «λ₀» F)
    (hdist : ∀ A : Set T, μ (f '' A) ≤ ENNReal.ofReal D * ν A) :
    μ (f '' E) ≤ ENNReal.ofReal (D * J * V * h ^ 2) := by
  apply (hdist E).trans
  apply (mul_le_mul_of_nonneg_left
    (hchart.trans (mul_le_mul_of_nonneg_left harea (by positivity)))
    (show 0 ≤ ENNReal.ofReal D by positivity)).trans
  rw [← ENNReal.ofReal_mul (show 0 ≤ J * h ^ 2 by positivity),
    ← ENNReal.ofReal_mul hD, show D * (J * h ^ 2 * V) = D * J * V * h ^ 2 by ring]

/-- A directed bound may use the original ray if it avoids the inner
disk. Otherwise it only assumes comparison with the other minimizing
inner segment. -/
def Competitor {T S : Type*} (f : T → S) (τ₁ τ₂ : S → ℝ)
    (d₁ d₂ : T → ℝ) (ε : ℝ) : Prop :=
  ∀ x : S, τ₁ x ≤ τ₂ x + ε ∨
    ∃ z : T, f z = x ∧ τ₁ x ≤ τ₂ x + (d₁ z - d₂ z) + ε

theorem competitor_bound {T S : Type*} {f : T → S} {E : Set T}
    {τ₁ τ₂ : S → ℝ} {d₁ d₂ : T → ℝ} {A ε : ℝ} (hA : 0 ≤ A)
    (hcmp : Competitor f τ₁ τ₂ d₁ d₂ ε)
    (hinner : ∀ z ∉ E, d₁ z - d₂ z ≤ A) :
    ∀ x ∉ f '' E, τ₁ x ≤ τ₂ x + A + ε := by
  intro x hx
  rcases hcmp x with h | ⟨z, hz, h⟩
  · linarith only [h, hA]
  · have hgood : z ∉ E := fun he => hx ⟨z, he, hz⟩
    linarith only [h, hinner z hgood]

/-- Separate Taylor errors for each metric and an error between the
two stationary values. These are measured on the inner circle, not on
the observation circle. -/
theorem inner_distance {T : Type*} {d₁ d₂ P₁ P₂ : T → ℝ} {ε : ℝ} {E : Set T}
    (h₁ : ∀ z ∉ E, |d₁ z - P₁ z| ≤ ε)
    (h₂ : ∀ z ∉ E, |d₂ z - P₂ z| ≤ ε)
    (hs : ∀ z ∉ E, |P₁ z - P₂ z| ≤ ε) :
    ∀ z ∉ E, |d₁ z - d₂ z| ≤ 3 * ε := by
  intro z hz
  obtain ⟨ha, hb⟩ := abs_le.mp (h₁ z hz)
  obtain ⟨hc, hd⟩ := abs_le.mp (h₂ z hz)
  obtain ⟨he, hf⟩ := abs_le.mp (hs z hz)
  exact abs_le.mpr ⟨by linarith only [ha, hd, he], by linarith only [hb, hc, hf]⟩

/-- Analytic interface prior to passing to Σ. U is the parameter plane,
T the inner chord space, and S the observation endpoint space. -/
def InnerPhaseInput {P U T S : Type*}
    [MeasurableSpace U] [MeasurableSpace T] [MeasurableSpace S]
    («λ₀» : Measure U) (ν : Measure T) (μ : Measure S)
    (adm : P → Prop) (C₂ X Z : P → ℝ) (τ₁ τ₂ : P → S → ℝ) (m : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ A C h₀ : ℝ, 0 < A ∧ 0 < C ∧ 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∃ p : P, adm p ∧ C₂ p ≤ C * h ^ (m - 2) ∧
      A * h ^ m - C * h ^ (2 * m - 4) ≤ Z p ∧
      A * h ^ (m + 1 / 2) - C * h ^ (2 * m - 4) ≤ X p ∧
      ∃ (F : Set U) (E : Set T) (f g : T → S) (d₁ d₂ P₁ P₂ : T → ℝ),
      «λ₀» F ≤ ENNReal.ofReal C ∧
      ν E ≤ ENNReal.ofReal (C * h ^ 2) * «λ₀» F ∧
      (∀ B : Set T, μ (f '' B) ≤ ENNReal.ofReal C * ν B) ∧
      (∀ B : Set T, μ (g '' B) ≤ ENNReal.ofReal C * ν B) ∧
      (∀ z ∉ E, |d₁ z - P₁ z| ≤ C * h ^ M) ∧
      (∀ z ∉ E, |d₂ z - P₂ z| ≤ C * h ^ M) ∧
      (∀ z ∉ E, |P₁ z - P₂ z| ≤ C * h ^ M) ∧
      Competitor f (τ₁ p) (τ₂ p) d₁ d₂ (C * h ^ (M + 1)) ∧
      Competitor g (τ₂ p) (τ₁ p) d₂ d₁ (C * h ^ (M + 1))

/-- Extension of the inner data to the original observation circle.
All enlarged constants are fixed before selecting h. -/
theorem extend_inner_phases {P U T S : Type*}
    [MeasurableSpace U] [MeasurableSpace T] [MeasurableSpace S]
    {«λ₀» : Measure U} {ν : Measure T} {μ : Measure S}
    {adm : P → Prop} {C₂ X Z : P → ℝ} {τ₁ τ₂ : P → S → ℝ} {m : ℝ}
    (h : InnerPhaseInput «λ₀» ν μ adm C₂ X Z τ₁ τ₂ m) :
    PhaseConstruction μ adm C₂ X Z τ₁ τ₂ m := by
  intro M hM
  obtain ⟨A, C, h₀, hA, hC, hh₀, hi⟩ := h M hM
  let B := 3 * C + C * C * C
  have h₁ : 3 * C ≤ B := le_add_of_nonneg_right (by positivity)
  have h₂ : C * C * C ≤ B := le_add_of_nonneg_left (by positivity)
  have h₃ : C ≤ B := by linarith only [hC, h₁]
  refine ⟨A, B, h₀, hA, hC.trans_le h₃, hh₀, ?_⟩
  intro u hu hut
  obtain ⟨p, hp, hC₂, hz, hx, F, E, f, g, d₁, d₂, P₁, P₂, hF, hE,
      hf, hg, he₁, he₂, hs, hcmp₁, hcmp₂⟩ := hi u hu hut
  have hb := mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hu.le (2 * m - 4))
  have hm := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hu.le M)
  have ho := mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hu.le (M + 1))
  have harea := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₂ (sq_nonneg u))
  have hdist := inner_distance he₁ he₂ hs
  have hpos : 0 ≤ 3 * (C * u ^ M) := by positivity
  refine ⟨p, hp, hC₂.trans (mul_le_mul_of_nonneg_right h₃ (by positivity)),
    (sub_le_sub_left hb _).trans hz, (sub_le_sub_left hb _).trans hx,
    f '' E, g '' E, (cone_area hC.le hC.le hC.le hF hE hf).trans harea,
    (cone_area hC.le hC.le hC.le hF hE hg).trans harea, ?_, ?_⟩
  · intro x hx'
    have hu' := competitor_bound (E := E) hpos hcmp₁
      (fun z hze => (abs_le.mp (hdist z hze)).2) x hx'
    linarith only [hu', hm, ho]
  · intro x hx'
    have hu' := competitor_bound (E := E) hpos hcmp₂
      (fun z hze => by linarith only [(abs_le.mp (hdist z hze)).1]) x hx'
    linarith only [hu', hm, ho]

/-! ### Oscillatory and localized perturbations at 2104–2148 -/

def perturbationScale (m j K δ : ℝ) : ℝ :=
  (K / δ) ^ (m + 1 / 2 + j)⁻¹

/-- Exact choice of N in 2112.  j=0 and j=1 are respectively the
oscillatory and localized examples. -/
theorem perturbation_identities {m j K δ : ℝ} (hm : 5 ≤ m) (hj : 0 ≤ j)
    (hd : 0 < δ) (hk : δ ≤ K) :
    let N := perturbationScale m j K δ
    1 ≤ N ∧ N ^ (-m) = (δ / K) ^ (m / (m + 1 / 2 + j)) ∧
      K * N ^ (-(m + j) - 1 / 2) = δ := by
  let a := m + 1 / 2 + j
  have ha : 0 < a := by unfold a; linarith
  have hk₀ := hd.trans_le hk
  have hbase : 1 ≤ K / δ := (le_div_iff₀ hd).mpr (by rw [one_mul]; exact hk)
  have hb := zero_lt_one.trans_le hbase
  change 1 ≤ (K / δ) ^ a⁻¹ ∧ ((K / δ) ^ a⁻¹) ^ (-m) = (δ / K) ^ (m / a) ∧
    K * ((K / δ) ^ a⁻¹) ^ (-(m + j) - 1 / 2) = δ
  refine ⟨Real.one_le_rpow hbase (by positivity), ?_, ?_⟩
  · rw [← Real.rpow_mul hb.le, show a⁻¹ * -m = -(m / a) by ring,
      Real.rpow_neg_eq_inv_rpow, inv_div]
  · rw [show -(m + j) - 1 / 2 = -a by unfold a; ring,
      Real.rpow_neg (Real.rpow_nonneg hb.le _), Real.rpow_inv_rpow hb.le ha.ne',
      inv_div, mul_div_cancel₀ _ hk₀.ne']

/-- Plane-wave replacement at 2121–2123, including m=5,j=0.
At that endpoint the estimate uses a², with no assumed decay. -/
theorem born_error {N K m j : ℝ} (hN : 1 ≤ N) (hK : 0 < K)
    (hm : 5 ≤ m) (hj : 0 ≤ j) (hsmall : K ≤ N ^ ((m + j + 1) / 2)) :
    K ^ ((5 : ℝ) / 2) * N ^ (-2 * m - 2 * j) ≤ K * N ^ (-(m + j) - 1 / 2) := by
  have hn := zero_lt_one.trans_le hN
  have hk := Real.rpow_le_rpow hK.le hsmall (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  rw [← Real.rpow_mul hn.le] at hk
  have he : K ^ ((5 : ℝ) / 2) = K * K ^ ((3 : ℝ) / 2) := by
    rw [mul_comm K, ← Real.rpow_add_one hK.ne']
    norm_num
  rw [he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hn.le _)).trans
  rw [← Real.rpow_add hn]
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

theorem optical_ratios {N K m j : ℝ} (hN : 1 ≤ N) (hK : 0 < K)
    (hm : 5 ≤ m) (hj : j ≤ 1) (hlarge : N ^ ((m + j + 1) / 2) ≤ K) :
    let δ := K * N ^ (-(m + j) - 1 / 2)
    K * N ^ (2 - 2 * m) ≤ δ * N ^ (-(3 : ℝ) / 2) ∧
      N ^ (2 - m) ≤ δ ∧ K⁻¹ ≤ δ * N ^ (-(1 : ℝ) / 2) := by
  have hn := zero_lt_one.trans_le hN
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, ← Real.rpow_add hn]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) hK.le
  · apply le_trans _ (mul_le_mul_of_nonneg_right hlarge
      (Real.rpow_nonneg hn.le (-(m + j) - 1 / 2)))
    rw [← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  · rw [mul_assoc, ← Real.rpow_add hn,
      show -(m + j) - 1 / 2 + -(1 : ℝ) / 2 = -(m + j + 1) by ring,
      Real.rpow_neg hn.le, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hK
        (Real.rpow_pos_of_pos hn _), one_mul]
    have hs := pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) hlarge 2
    rw [← Real.rpow_mul_natCast hn.le,
      show (m + j + 1) / 2 * ↑(2 : ℕ) = m + j + 1 by push_cast; ring,
      sq K] at hs
    exact hs

/-- Choosing the amplitude and N.  A and B include the fixed constants
multiplying a and a², C bounds the two decaying terms. -/
theorem perturbed_data {N K m j A B C δ e : ℝ}
    (hN : 1 ≤ N) (hK : 0 < K) (hm : 5 ≤ m) (hj₀ : 0 ≤ j) (hj : j ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hAB : A + B ≤ 1)
    (hAC : 2 * A + 2 * C * N ^ (-(1 : ℝ) / 2) ≤ 1)
    (hδ : δ = K * N ^ (-(m + j) - 1 / 2))
    (hborn : K ≤ N ^ ((m + j + 1) / 2) →
      e ≤ A * δ + B * (K ^ ((5 : ℝ) / 2) * N ^ (-2 * m - 2 * j)))
    (hopt : N ^ ((m + j + 1) / 2) < K →
      e ≤ A * δ + C * (K * N ^ (2 - 2 * m)) + A * N ^ (2 - m) + C * K⁻¹) :
    e ≤ δ := by
  have hd : 0 ≤ δ := by rw [hδ]; positivity
  rcases le_or_gt K (N ^ ((m + j + 1) / 2)) with h | h
  · have hb := (born_error hN hK hm hj₀ h).trans_eq hδ.symm
    linarith only [hborn h, mul_le_mul_of_nonneg_left hb hB,
      mul_le_mul_of_nonneg_right hAB hd]
  · obtain ⟨h₁, h₂, h₃⟩ := optical_ratios hN hK hm hj h.le
    rw [← hδ] at h₁ h₂ h₃
    have hs : N ^ (-(3 : ℝ) / 2) ≤ N ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have h₁' := h₁.trans (mul_le_mul_of_nonneg_left hs hd)
    linarith only [hopt h, mul_le_mul_of_nonneg_left h₁' hC,
      mul_le_mul_of_nonneg_left h₂ hA, mul_le_mul_of_nonneg_left h₃ hC,
      mul_le_mul_of_nonneg_right hAC hd]

#print axioms cosine_antisymmetry
#print axioms rotation_selection
#print axioms angular_gap
#print axioms factorial_lower
#print axioms tilted_tail
#print axioms angular_tail
#print axioms logScale_one
#print axioms radius_budget
#print axioms tail_tolerance
#print axioms tail_from_modes
#print axioms phase_transform
#print axioms constant_mode
#print axioms formal_orders
#print axioms concentrated_size
#print axioms concentrated_from_construction
#print axioms concentrated_optical_energy
#print axioms optical_tolerance
#print axioms cone_area
#print axioms competitor_bound
#print axioms inner_distance
#print axioms extend_inner_phases
#print axioms perturbation_identities
#print axioms born_error
#print axioms optical_ratios
#print axioms perturbed_data

end Helmholtz.Simple
end
