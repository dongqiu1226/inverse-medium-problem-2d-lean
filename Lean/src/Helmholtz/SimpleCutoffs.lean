import Helmholtz.SimpleRates

/-!
# Uniform cutoffs in the proof of Theorem 1.2

The constants below do not depend on the pair of media, k or η. In
particular, b is chosen before c. The prior bound B may depend on c.
The H⁻¹ᐟ² and ray estimates themselves are still geometric obligations.
-/

noncomputable section
namespace Helmholtz.Simple

/-- An explicit threshold for any positive real power. -/
theorem power_threshold {A p : ℝ} (ha : 0 < A) (hp : 0 < p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, 0 ≤ x → x ≤ ε → A * x ^ p ≤ 1 / 2 := by
  let q := 1 / 2 / A
  have hq : 0 < q := by unfold q; positivity
  refine ⟨q ^ p⁻¹, by positivity, ?_⟩
  intro x hx hu
  have hh := Real.rpow_le_rpow hx hu hp.le
  rw [Real.rpow_inv_rpow hq.le hp.ne'] at hh
  rw [mul_comm]
  exact (le_div_iff₀ ha).mp hh

/-- All smallness conditions in FineInput can be arranged in sequence.
Z₀ is an a priori maximum-norm bound on the difference. Frequencies are
subject only to r=1/k ≤ r₀. -/
theorem uniform_fine_cutoffs {C Z₀ m : ℝ} (hC : 0 < C) (hZ : 0 ≤ Z₀) :
    ∃ b c B r₀ : ℝ, 0 < b ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧ 0 < r₀ ∧ r₀ ≤ 1/2 ∧
      4 * C ^ 2 ≤ b ^ ((1 : ℝ) / 2) ∧
      C * (c ^ ((3 : ℝ) / 2) * fineCost m C b + c ^ ((3 : ℝ) / 2) + c) ≤ 1 / 2 ∧
      Z₀ ≤ B * c ^ m ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ r₀ → b * r ≤ 1 ∧
        C * (C ^ 2 * C ^ ((11 : ℝ) / 15) * r ^ ((13 : ℝ) / 75)) ≤ 1 / 2 := by
  let b := (4 * C ^ 2) ^ 2
  have hb : 0 < b := by unfold b; positivity
  have hb' : 4 * C ^ 2 ≤ b ^ ((1 : ℝ) / 2) := by
    unfold b
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  let F := fineCost m C b
  have hF : 0 ≤ F := by unfold F fineCost; positivity
  let D := C * (F + 2)
  have hD : 0 < D := by unfold D; positivity
  let c := min 1 ((1 / 2) / D)
  have hc : 0 < c := by unfold c; positivity
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hcp : c ^ ((3 : ℝ) / 2) ≤ c :=
    Real.rpow_le_self_of_le_one hc.le hc₁ (by norm_num)
  have hsmall : C * (c ^ ((3 : ℝ) / 2) * F + c ^ ((3 : ℝ) / 2) + c) ≤ 1 / 2 := by
    have hcD := (le_div_iff₀ hD).mp (show c ≤ 1 / 2 / D from min_le_right _ _)
    refine le_trans ?_ hcD
    unfold D
    rw [mul_left_comm c C]
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith only [hcp, mul_le_mul_of_nonneg_right hcp hF]
  have hcM := Real.rpow_pos_of_pos hc m
  obtain ⟨ε, he, hs⟩ := power_threshold
    (show 0 < C * (C ^ 2 * C ^ ((11 : ℝ) / 15)) by positivity)
    (by norm_num : (0 : ℝ) < 13 / 75)
  refine ⟨b, c, Z₀ / c ^ m + 1, min (1 / 2) (min b⁻¹ ε),
    hb, hc, hc₁, by positivity, by positivity, min_le_left _ _, hb', hsmall, ?_, ?_⟩
  · rw [add_mul, div_mul_cancel₀ _ hcM.ne', one_mul]
    exact le_add_of_nonneg_right hcM.le
  · intro r hr hu
    have hh := hu.trans (min_le_right _ _)
    constructor
    · have hrb : r ≤ b⁻¹ := hh.trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_left hrb hb.le).trans_eq (mul_inv_cancel₀ hb.ne')
    · simpa only [mul_assoc] using hs r hr (hh.trans (min_le_right _ _))

/-- In the branch η ≥ 1/k the smallness condition in CoarseInput follows
from the preliminary phase estimate with one uniform data threshold. -/
theorem uniform_coarse_cutoff {C A m : ℝ} (hC : 0 < C) (hA : 0 < A) (hm : 5 ≤ m) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧
    ∀ t r X : ℝ, 0 ≤ r → r ≤ t → t ≤ t₀ → 0 ≤ X →
      X ≤ A * ((t + r) * r + (t + r) ^ (m + 1)) ^ ((4 : ℝ)/5) →
      C ^ 2 * X ^ ((1 : ℝ)/15) ≤ 1 / 2 := by
  obtain ⟨ε, he, hs⟩ := power_threshold (show 0 < C ^ 2 by positivity)
    (by norm_num : (0 : ℝ) < 1 / 15)
  let u := (ε / A) ^ (((4 : ℝ) / 5)⁻¹)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨min (1 / 2) (u / 4), by positivity, min_le_left _ _, ?_⟩
  intro t r X hr hrt ht hx hb
  have ht₁ := ht.trans (min_le_left _ _)
  have ht₂ := ht.trans (min_le_right _ _)
  have ht₀ := hr.trans hrt
  have hd : t + r ≤ 1 := by linarith
  have h₁ := Real.rpow_le_self_of_le_one (add_nonneg ht₀ hr) hd
    (show 1 ≤ m + 1 by linarith)
  have h₂ := mul_le_of_le_one_right (add_nonneg ht₀ hr) (show r ≤ 1 by linarith)
  have h₃ : (t + r) * r + (t + r) ^ (m + 1) ≤ u := by linarith
  have hh := Real.rpow_le_rpow (by positivity) h₃ (by norm_num : (0 : ℝ) ≤ 4 / 5)
  unfold u at hh
  rw [Real.rpow_inv_rpow (by positivity) (by norm_num)] at hh
  apply hs X hx
  apply hb.trans
  rw [mul_comm]
  exact (le_div_iff₀ hA).mp hh

/-- In the branch η ≤ 1/k the very same preliminary estimate gives
the exponent 8/5 required in FineInput.preliminary. -/
theorem preliminary_fine {A m t r X : ℝ} (hA : 0 ≤ A) (hm : 5 ≤ m) (ht : 0 ≤ t)
    (htr : t ≤ r) (hr : r ≤ 1 / 2)
    (hx : X ≤ A * ((t + r) * r + (t + r) ^ (m + 1)) ^ ((4 : ℝ) / 5)) :
    X ≤ A * 6 ^ ((4 : ℝ) / 5) * r ^ ((8 : ℝ) / 5) := by
  have hr₀ := ht.trans htr
  have hd : t + r ≤ 1 := by linarith
  have h₁ : (t + r) ^ (m + 1) ≤ (t + r) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' (add_nonneg ht hr₀) hd
      (by positivity) (by push_cast; linarith)
  have h₂ : t + r ≤ 2 * r := by linarith
  have h₃ : (t + r) * r + (t + r) ^ (m + 1) ≤ 6 * r ^ 2 := by
    linarith only [h₁, mul_le_mul_of_nonneg_right h₂ hr₀,
      pow_le_pow_left₀ (add_nonneg ht hr₀) h₂ 2]
  have h := Real.rpow_le_rpow (by positivity) h₃ (by norm_num : (0 : ℝ) ≤ 4 / 5)
  rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast_mul hr₀,
    show (↑(2 : ℕ) : ℝ) * (4 / 5) = 8 / 5 by norm_num] at h
  rw [mul_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_left h hA)

#print axioms power_threshold
#print axioms uniform_fine_cutoffs
#print axioms uniform_coarse_cutoff
#print axioms preliminary_fine
end Helmholtz.Simple
end
