import Mathlib.Analysis.Calculus.Deriv.Support
import Helmholtz.P1S6Project

/-! Section 6. Compact test functions and the exact finite orthogonal decomposition. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {q : ℝ} {f e : ℝ → ℝ} {m : ℕ}

theorem Decays.of_compact (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Decays f := by
  have h : Continuous (fun y => f y * Real.exp |y|) :=
    hf.continuous.mul (continuous_id.abs.rexp)
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport f) from hc).exists_bound_of_continuousOn h.continuousOn
  refine ⟨hf,1,zero_lt_one,|C|,abs_nonneg _,fun y => ?_⟩
  by_cases hy : f y = 0
  · rw [hy,abs_zero]; positivity
  have he := hC y (subset_tsupport _ hy)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] at he
  rw [neg_one_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact he.trans (le_abs_self _)

theorem Strong.of_compact (q : ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Strong q f := by
  have hd := Decays.of_compact hf hc
  have hdd := Decays.of_compact (derivative_smooth hf) hc.deriv
  have hd₂ := Decays.of_compact (derivative_smooth (derivative_smooth hf)) hc.deriv.deriv
  have hn : Decays (fun y => q*(q+1) * index y*f y) := by
    have hs : ContDiff ℝ ∞ index := by
      unfold index
      exact contDiff_const.div (Real.contDiff_cosh.pow 2)
        (fun y => pow_ne_zero _ (Real.cosh_pos _).ne')
    exact Decays.of_compact ((contDiff_const.mul hs).mul hf) hc.mul_left
  exact ⟨⟨hd,hdd⟩,hd₂.neg.sub hn⟩

theorem remove_exact (hf : Decays f) (he : Decays e) (hp : 0 < pair e e) :
    pair f f = pair (remove f e) (remove f e) + coefficient f e ^ 2 * pair e e := by
  unfold remove
  rw [pair_square hf he,pair_symm e f]
  have hh : coefficient f e * pair e e = pair f e := div_mul_cancel₀ _ hp.ne'
  linear_combination -2 * coefficient f e * hh

theorem Strong.energy (hf : Strong q f) (hm : (m:ℝ) ≤ q) :
    pair f f = pair (residual q f m) (residual q f m) +
      ∑ j ∈ Finset.range m, coefficient f (mode q j)^2 * pair (mode q j) (mode q j) := by
  induction m with
  | zero => simp [residual]
  | succ m ih =>
    rw [Nat.cast_succ] at hm
    have ht : (m:ℝ) < q := by linarith
    have hr := hf.residual_strong ht.le
    have he := remove_exact hr.toDecays (mode_regular m ht).toDecays (mode_pos ht)
    rw [hf.residual_coeff ht le_rfl] at he
    rw [residual,Finset.sum_range_succ]
    linear_combination ih ht.le + he

#print axioms Decays.of_compact
#print axioms Strong.of_compact
#print axioms remove_exact
#print axioms Strong.energy
end Helmholtz.Instability.P1Strip
