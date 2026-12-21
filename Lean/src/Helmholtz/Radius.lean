import Mathlib

/-! Scalar parts of lines 184–188, 742–747 and 1354–1428. No PDE estimate is assumed. -/

noncomputable section
namespace Helmholtz2D.Radius

def logBudget (δ : ℝ) := Real.log (Real.exp 1 + 1 / δ)
def denom (K L : ℝ) := Real.log (Real.exp 1 + L / K)
def radius (K δ : ℝ) := K + logBudget δ / denom K (logBudget δ)

theorem log_lower {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ Real.log (Real.exp 1 + t) := by
  have h := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right ht :
    Real.exp 1 ≤ Real.exp 1 + t)
  rw [Real.log_exp] at h
  exact h

theorem budget_one {δ : ℝ} (hd : 0 < δ) : 1 ≤ logBudget δ :=
  log_lower (by positivity : 0 ≤ 1 / δ)

theorem denom_one {K L : ℝ} (hk : 0 < K) (hl : 0 ≤ L) : 1 ≤ denom K L :=
  log_lower (div_nonneg hl hk.le)

theorem radius_ge {K δ : ℝ} (hk : 0 < K) (hd : 0 < δ) : K ≤ radius K δ := by
  have hl : 0 ≤ logBudget δ := le_trans zero_le_one (budget_one hd)
  exact le_add_of_nonneg_right (div_nonneg hl (le_trans zero_le_one (denom_one hk hl)))

/-- The positive-tolerance formulation of divergence as δ tends to zero from above. -/
theorem arbitrarily_large {K M : ℝ} (hk : 0 < K) (hm : 0 < M) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → M ≤ radius K δ := by
  let T := 2*M/K
  have ht : 0 < T := by unfold T; positivity
  let A := 2 * (M * (Real.exp 1 / T + T))
  refine ⟨1 / Real.exp A, by positivity, ?_⟩
  intro δ hd hsmall
  have he : Real.exp A ≤ 1 / δ := by
    calc
      Real.exp A = 1 / (1 / Real.exp A) := by simp
      _ ≤ 1 / δ := one_div_le_one_div_of_le hd hsmall
  let L := logBudget δ
  have hl : 0 ≤ L := le_trans zero_le_one (budget_one hd)
  have ha : A ≤ L := by
    have h := Real.log_le_log (Real.exp_pos A) (he.trans
      (le_add_of_nonneg_left (Real.exp_pos 1).le))
    rw [Real.log_exp] at h
    exact h
  let z := Real.exp 1 + L / K
  have hz : 0 < z := by unfold z; positivity
  have hlog : Real.log z ≤ z/T + T := by
    have h := Real.log_le_sub_one_of_pos (div_pos hz ht)
    rw [Real.log_div hz.ne' ht.ne'] at h
    linarith [Real.log_le_sub_one_of_pos ht]
  have hid : M * (z / T + T) = A / 2 + L / 2 := by
    dsimp [z, A, T]
    field_simp
    <;> ring
  have hpos : 0 < denom K L := lt_of_lt_of_le zero_lt_one (denom_one hk hl)
  have hprod : M * denom K L ≤ L := by
    calc
      M * denom K L ≤ M * (z / T + T) := mul_le_mul_of_nonneg_left hlog hm.le
      _ = A/2 + L/2 := hid
      _ ≤ L := by linarith
  exact ((le_div_iff₀ hpos).mpr hprod).trans (le_add_of_nonneg_left hk.le)

/-- The cost inequality in Corollary 3.1. Only the upper bound on the cutoff is used. -/
theorem cost_le {K L γ N : ℝ} (hk : 0 < K) (hl : 0 ≤ L)
    (hg1 : γ ≤ 1) (hn : 0 ≤ N) (hc : N ≤ γ * (L / denom K L)) :
    N * Real.log (Real.exp 1 + N / K) ≤ γ * L := by
  have hd := denom_one hk hl
  have hd' := lt_of_lt_of_le zero_lt_one hd
  have hnL : N ≤ L := calc
    N ≤ γ * (L / denom K L) := hc
    _ ≤ 1 * (L / denom K L) := mul_le_mul_of_nonneg_right hg1 (div_nonneg hl hd'.le)
    _ ≤ L := by
      rw [one_mul, div_le_iff₀ hd']
      exact le_mul_of_one_le_right hl hd
  have hlog : Real.log (Real.exp 1 + N/K) ≤ denom K L :=
    Real.log_le_log (by positivity) (add_le_add (le_refl _) (div_le_div_of_nonneg_right hnL hk.le))
  calc
    _ ≤ N * denom K L := mul_le_mul_of_nonneg_left hlog hn
    _ ≤ (γ * (L / denom K L)) * denom K L := mul_le_mul_of_nonneg_right hc hd'.le
    _ = γ * L := by rw [mul_assoc, div_mul_cancel₀ _ hd'.ne']

def step (a : ℝ) := max 0 (a - 1 / 4)

theorem annular_steps :
    step (7/8) = 5/8 ∧ step (5/8) = 3/8 ∧ step (3/8) = 1/8 ∧ step (1/8) = 0 := by
  norm_num [step, max_def]

#print axioms log_lower
#print axioms budget_one
#print axioms denom_one
#print axioms radius_ge
#print axioms arbitrarily_large
#print axioms cost_le
#print axioms annular_steps

end Helmholtz2D.Radius
end
