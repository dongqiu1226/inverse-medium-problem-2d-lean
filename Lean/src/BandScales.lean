import ContinuousBand

/-!
Lemma 5.4. Choose an effective phase frequency within the available
window width. In the saturated case the inverse eighth power of this
frequency contributes the twentieth power of the squared gap budget.
-/
noncomputable section
namespace Helmholtz.Simple.ContinuousBand
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift

open Helmholtz.Simple.OpticalEstimate

def transition (M ε : ℝ) := (64*(M+1))^8 * (153760*ε)^20

theorem window_scales {K M ε L : ℝ} (hk : 0 < K) (hm : 0 ≤ M)
    (hl : 0 < L) (hs : 3844000*ε ≤ L^2) :
    ∃ k r : ℝ, 0 < k ∧ k ≤ K ∧ 0 < r ∧ 5*r ≤ L ∧
      k*(M+1)*(2*r)^5 ≤ 1/2 ∧ 76880*ε < r^2 ∧
      (k⁻¹)^8 ≤ (K⁻¹)^8 + transition M ε := by
  by_cases he : 0 < ε
  · let r := Real.sqrt (153760*ε)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr₂ : r^2 = 153760*ε := Real.sq_sqrt (by positivity)
    have hrL : 5*r ≤ L := by nlinarith
    let W := 64*(M+1)*r^5
    have hW : 0 < W := by unfold W; positivity
    let k := min K W⁻¹
    have hpos : 0 < k := lt_min hk (inv_pos.mpr hW)
    refine ⟨k,r,hpos,min_le_left _ _,hr,hrL,?_,by linarith,?_⟩
    · have h₁ := mul_le_mul_of_nonneg_right (show k ≤ W⁻¹ from min_le_right _ _) hW.le
      rw [inv_mul_cancel₀ hW.ne'] at h₁
      unfold W at h₁
      linarith only [h₁]
    · have heq : W^8 = transition M ε := by
        unfold transition W
        rw [← hr₂]
        ring
      rw [← heq]
      unfold k
      rcases le_total K W⁻¹ with h|h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h,inv_inv]
        exact le_add_of_nonneg_left (by positivity)
  · have h₀ := le_of_not_gt he
    have h₁ : (76880*ε)^5 * radiusCost L (M+1) K ^ 2 < 1 := by
      have h₂ : (76880*ε)^5 ≤ 0 := by
        rw [show (5:ℕ) = 4+1 by rfl,pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h₂ (sq_nonneg _)) zero_lt_one
    obtain ⟨r,hr,hrL,hr₅,hs'⟩ := select_radius hl (by positivity : 0 ≤ M+1) h₁
    rw [abs_of_pos hk] at hr₅
    exact ⟨K,r,hk,le_rfl,hr,hrL,hr₅,hs',le_add_of_nonneg_right (by unfold transition; positivity)⟩

/-- The explicit two-regime result. The input h is the already proved
single-frequency interpolation implication at effective frequencies.
This algebraic lemma does not alone assert a bound for a medium. -/
theorem window_algebra {K M ε L Y : ℝ} (hk : 0 < K) (hm : 0 ≤ M)
    (hl : 0 < L) (hy : 0 ≤ Y) (hs : 3844000*ε ≤ L^2)
    (h : ∀ k : ℝ, 0 < k → k ≤ K → ∀ r : ℝ, 0 < r → 5*r ≤ L →
      k*(M+1)*(2*r)^5 ≤ 1/2 → 76880*ε < r^2 →
      ∀ u : ℝ, 0 < u → ε ≤ (2*k/π)^2 * (L^2*(M+1)^2*u^10) →
        Y ≤ 97 * L^2*(M+1)^2*u^8) :
    (2/π)^8 * Y^5 ≤
      97^5 * L^2 * (M+1)^2 * ε^4 * ((K⁻¹)^8 + transition M ε) := by
  obtain ⟨k,r,hk₀,hk₁,hr,hrL,hr₅,hsmall,htr⟩ := window_scales hk hm hl hs
  have hi := optimize_step (A := L^2*(M+1)^2) (B := (2*k/π)^2)
    (ε := ε) (by positivity) (by positivity) hy (fun u hu hb => by
      simpa only [mul_assoc] using h k hk₀ hk₁ r hr hrL hr₅ hsmall u hu hb)
  calc
    _ = ((2*k/π)^2)^4 * Y^5 * (k⁻¹)^8 := by
      field_simp [hk₀.ne',Real.pi_ne_zero]
      <;> ring
    _ ≤ 97^5 * (L^2*(M+1)^2) * ε^4 * (k⁻¹)^8 :=
      mul_le_mul_of_nonneg_right hi (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc (97^5:ℝ)]
      exact mul_le_mul_of_nonneg_left htr (by positivity)

#print axioms window_scales
#print axioms window_algebra
end Helmholtz.Simple.ContinuousBand
end
