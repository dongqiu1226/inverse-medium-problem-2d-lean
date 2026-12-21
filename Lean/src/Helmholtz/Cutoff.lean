import Mathlib

/-! Corollary 3.1, lines 742–747. Here Q = K + L / log (e + L/K).
Only the elementary cutoff and the data term are treated. -/

namespace Helmholtz2D.Cutoff

/-- A uniform threshold, chosen only after the parameter γ. -/
theorem threshold (K₀ C₀ γ : ℝ) (hk₀ : 0 < K₀) (hc : 0 ≤ C₀) (hg : 0 < γ) :
    ∃ B : ℝ, 1 < B ∧ ∀ K Q : ℝ, K₀ ≤ K → B*K ≤ Q →
      2*K ≤ Q ∧ 4 ≤ γ*Q ∧ 4*C₀*K ≤ γ*Q ∧ 2*Real.exp 1 ≤ Q-K := by
  let A := 4 / γ + 2 * Real.exp 1
  let B := 2 + 4 * C₀ / γ + A / K₀
  have ha : 0 < A := by unfold A; positivity
  have hp : 0 ≤ 4 * C₀ / γ := by positivity
  refine ⟨B, ?_, ?_⟩
  · dsimp [B]
    linarith [div_pos ha hk₀]
  intro K Q hk hq
  have hk' : 0 < K := hk₀.trans_le hk
  have hA : A ≤ A / K₀ * K := by
    calc
      A = A / K₀ * K₀ := (div_mul_cancel₀ A hk₀.ne').symm
      _ ≤ A / K₀ * K := mul_le_mul_of_nonneg_left hk (div_nonneg ha.le hk₀.le)
  dsimp [B] at hq
  rw [add_mul, add_mul] at hq
  have h1 : 2*K + 4*C₀/γ*K + A ≤ Q := by linarith
  have hkC := mul_nonneg hp hk'.le
  have hh : 4*C₀/γ*K ≤ Q := by linarith
  have hgQ := mul_le_mul_of_nonneg_left hh hg.le
  have heq : γ * (4*C₀/γ*K) = 4*C₀*K := by
    field_simp
  have hA' : A ≤ Q - K := by linarith
  dsimp [A] at hA'
  have hg4 : 4 / γ ≤ Q := by linarith [Real.exp_pos 1]
  refine ⟨by linarith, ?_, by linarith only [heq, hgQ], ?_⟩
  · rw [mul_comm γ Q]
    exact (div_le_iff₀ hg).mp hg4
  · linarith [show (0:ℝ) < 4 / γ by positivity]

/-- Take the natural-number floor on the very same real cutoff. -/
theorem chooseN {K C₀ γ L : ℝ} (hk : 0 < K) (hl : 0 ≤ L)
    (hg : 0 < γ) (hg1 : γ ≤ 1)
    (Q : ℝ) (hq : Q = K + L / Real.log (Real.exp 1 + L/K))
    (h2 : 2*K ≤ Q) (h4 : 4 ≤ γ*Q) (hc : 4*C₀*K ≤ γ*Q) :
    let N := ⌊γ * (Q-K)⌋₊
    C₀*K ≤ (N:ℝ) ∧ (γ/4)*Q ≤ (N:ℝ) ∧ (N:ℝ) ≤ γ*Q ∧
      (N:ℝ) * Real.log (Real.exp 1 + (N:ℝ)/K) ≤ γ*L := by
  let D := Real.log (Real.exp 1 + L/K)
  have hd : 1 ≤ D := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (div_nonneg hl hk.le) :
        Real.exp 1 ≤ Real.exp 1 + L/K)
    rw [Real.log_exp] at h
    exact h
  have hd' : 0 < D := lt_of_lt_of_le zero_lt_one hd
  have hdiff : Q-K = L/D := by
    change Q = K + L/D at hq
    linarith only [hq]
  let N := ⌊γ * (Q-K)⌋₊
  have h0 : 0 ≤ Q-K := by linarith
  have hu : (N:ℝ) ≤ γ*(Q-K) := Nat.floor_le (mul_nonneg hg.le h0)
  have hv : γ*(Q-K) < (N:ℝ) + 1 := Nat.lt_floor_add_one _
  have hn : γ/4*Q ≤ (N:ℝ) := by
    nlinarith only [hv,h4,mul_le_mul_of_nonneg_left h2 hg.le]
  have hNL : (N:ℝ) ≤ L := by
    calc
      (N:ℝ) ≤ γ*(Q-K) := hu
      _ ≤ 1*(Q-K) := mul_le_mul_of_nonneg_right hg1 h0
      _ ≤ L := by rw [one_mul, hdiff, div_le_iff₀ hd']; exact le_mul_of_one_le_right hl hd
  have hlog : Real.log (Real.exp 1 + (N:ℝ)/K) ≤ D :=
    Real.log_le_log (by positivity)
      (add_le_add (le_refl _) (div_le_div_of_nonneg_right hNL hk.le))
  refine ⟨by linarith only [hc, hn], hn, ?_, ?_⟩
  · exact hu.trans (mul_le_mul_of_nonneg_left (by linarith) hg.le)
  · calc
      (N:ℝ) * Real.log (Real.exp 1 + (N:ℝ)/K)
          ≤ (N:ℝ) * D := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)
      _ ≤ γ * (Q-K) * D := mul_le_mul_of_nonneg_right hu hd'.le
      _ = γ*L := by rw [hdiff, mul_assoc, div_mul_cancel₀ _ hd'.ne']

/-- The data-error factor, with the tolerance strictly positive. -/
theorem exp_error {δ L p : ℝ} (hd : 0 < δ)
    (hl : L = Real.log (Real.exp 1 + 1/δ))
    (hlarge : 2 * Real.exp 1 ≤ L) (hp : p ≤ L/2) :
    Real.exp p * δ ≤ 2 * Real.exp (-(L/2)) := by
  have he : Real.exp L = Real.exp 1 + 1/δ := by
    rw [hl, Real.exp_log (by positivity)]
  have hm : Real.exp 1 ≤ 1 / δ := by
    linarith [Real.add_one_le_exp L]
  have hm' := (le_div_iff₀ hd).mp hm
  have hsmall : δ * Real.exp L ≤ 2 := by
    rw [he,mul_add,mul_one_div,div_self hd.ne']
    linarith
  have hδ : δ ≤ 2 / Real.exp L := (le_div_iff₀ (Real.exp_pos L)).mpr hsmall
  calc
    Real.exp p * δ ≤ Real.exp (L/2) * (2 / Real.exp L) :=
      mul_le_mul (Real.exp_le_exp.mpr hp) hδ hd.le (Real.exp_pos _).le
    _ = 2 * (Real.exp (L/2) / Real.exp L) := by ring
    _ = 2 * Real.exp (-(L/2)) := by rw [← Real.exp_sub, show L/2-L = -(L/2) by ring]

#print axioms threshold
#print axioms chooseN
#print axioms exp_error

end Helmholtz2D.Cutoff
