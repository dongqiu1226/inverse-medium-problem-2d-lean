import FinishB4Rates

/-! main.tex 282. Superexponential precision. Both the divergence of
Q/K and the comparison of the entire rate with Q^(-m) are needed:
the first alone would not control the two data terms. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Data Filter
open scoped Topology
set_option maxHeartbeats 2200000

variable {m K δ a b : ℝ} {N : ℕ} {t : ℝ → ℝ}

theorem ratio_bound (hk : 0 < K) (hd : 0 < δ) :
    Real.log (1/δ) / K ≤
      2 * (effectiveRadius K δ/K) * Real.log (Real.exp 1 + effectiveRadius K δ/K) := by
  have h₁ : Real.log (1/δ) ≤ errorBudget δ :=
    Real.log_le_log (by positivity) (le_add_of_nonneg_left (Real.exp_pos 1).le)
  exact (div_le_div_of_nonneg_right (h₁.trans (radius_budget hk hd).2) hk.le).trans_eq
    (by unfold logScale; ring)

theorem cutoff_ratio (ht : ∀ᶠ K in atTop, 0 < t K)
    (h : Tendsto (fun K => Real.log (1/t K)/K) atTop atTop) :
    Tendsto (fun K => effectiveRadius K (t K)/K) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  let A := max 1 M
  have ha : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [ht,eventually_gt_atTop (0:ℝ),
    h.eventually (eventually_gt_atTop (2*A*Real.log (Real.exp 1 + A)))] with K hd hk hK
  apply (le_max_right 1 M).trans
  by_contra! hp
  let q := effectiveRadius K (t K)/K
  have hq : 0 < q := div_pos (hk.trans_le (radius_budget hk hd).1) hk
  have hl : 0 ≤ Real.log (Real.exp 1+q) :=
    zero_le_one.trans (Helmholtz2D.Radius.log_lower hq.le)
  have hb : Real.log (Real.exp 1+q) ≤ Real.log (Real.exp 1+A) :=
    Real.log_le_log (by positivity) (add_le_add le_rfl hp.le)
  exact hK.not_ge ((ratio_bound hk hd).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hp.le (by norm_num)) hb hl (by positivity)))

theorem tail_ratio (hm : 0 < m) (ht : ∀ᶠ K in atTop, 0 < t K)
    (h : Tendsto (fun K => Real.log (1/t K)/K) atTop atTop) :
    Tendsto (fun K => effectiveRadius K (t K)^(-m) / K^(-m)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop hm).comp (cutoff_ratio ht h)).congr' ?_
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with K hd hk
  change (effectiveRadius K (t K)/K)^(-m) = _
  rw [Real.div_rpow (hk.trans_le (radius_budget hk hd).1).le hk.le]

theorem high_precision (hK : 2 ≤ K) (hd : 0 < δ) (h : K ≤ Real.log (1/δ)) :
    δ ≤ K^(-(1:ℝ)) ∧ δ ≤ 1 ∧ effectiveRadius K δ ≤ 3*Real.log (1/δ) := by
  have hk : 0 < K := by linarith
  have he : Real.exp 1 ≤ 1/δ :=
    (Real.le_log_iff_exp_le (by positivity)).mp (by linarith)
  have hlow : 0 < errorBudget δ :=
    zero_lt_one.trans_le (Helmholtz2D.Radius.budget_one hd)
  have hu : errorBudget δ ≤ Real.log 2 + Real.log (1/δ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hj := logScale_one hk hlow.le
  have hf : errorBudget δ / logScale K (errorBudget δ) ≤ errorBudget δ :=
    (div_le_iff₀ (zero_lt_one.trans_le hj)).mpr (le_mul_of_one_le_right hlow.le hj)
  have hn : K ≤ -Real.log δ := by simpa only [one_div,Real.log_inv] using h
  refine ⟨?_,?_,?_⟩
  · rw [Real.rpow_def_of_pos hk,← Real.log_le_iff_le_exp hd]
    linarith [Real.log_le_sub_one_of_pos hk]
  · exact ((Real.log_le_iff_le_exp hd).mp (show Real.log δ ≤ 0 by linarith)).trans_eq
      Real.exp_zero
  unfold effectiveRadius
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

def sharpFactor (N : ℕ) : ℝ := 2*((N.factorial:ℝ)/(1/6:ℝ)^N)+1

theorem sharpFactor_pos (N : ℕ) : 0 < sharpFactor N := by
  unfold sharpFactor
  positivity

theorem tail_compare (hN : m+1 ≤ (N:ℝ)) (hK : 2 ≤ K) (hd : 0 < δ)
    (h : K ≤ Real.log (1/δ)) (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    let Q := effectiveRadius K δ
    let ψ := (δ/K)^a + δ^b + Q^(-m)
    Q^(-m) ≤ ψ ∧ ψ ≤ sharpFactor N * Q^(-m) := by
  let Q := effectiveRadius K δ
  have hk : 0 < K := by linarith
  have hq : 1 ≤ Q := (by linarith : (1:ℝ) ≤ K).trans (radius_budget hk hd).1
  obtain ⟨_,hδ,hu⟩ := high_precision hK hd h
  have he : δ^(1/2:ℝ) ≤ Real.exp (-((1/6)*Q)) := by
    rw [Real.rpow_def_of_pos hd,Real.exp_le_exp]
    rw [one_div,Real.log_inv] at hu
    change Q ≤ _ at hu
    linarith
  have hx := he.trans ((le_mul_of_one_le_left (Real.exp_pos _).le hq).trans
    (exponential_tail hq (by norm_num : (0:ℝ) < 1/6) hN))
  have hdiv : δ/K ≤ δ := (div_le_iff₀ hk).mpr
    (le_mul_of_one_le_right hd.le (by linarith))
  have h₁ := (Real.rpow_le_rpow (div_nonneg hd.le hk.le) hdiv (by linarith : 0 ≤ a)).trans
    ((Real.rpow_le_rpow_of_exponent_ge hd hδ ha).trans hx)
  have h₂ := (Real.rpow_le_rpow_of_exponent_ge hd hδ hb).trans hx
  change Q^(-m) ≤ (δ/K)^a + δ^b + Q^(-m) ∧
    (δ/K)^a + δ^b + Q^(-m) ≤ sharpFactor N * Q^(-m)
  refine ⟨le_add_of_nonneg_left (by positivity),?_⟩
  unfold sharpFactor
  linarith only [h₁,h₂]

#print axioms cutoff_ratio
#print axioms tail_ratio
#print axioms tail_compare
end Helmholtz.Simple.Diff
end
