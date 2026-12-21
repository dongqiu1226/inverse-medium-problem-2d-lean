import Helmholtz.P1S6RowBounds

/-! Section 6. A uniform local half-turn estimate for arbitrary compact fields.
Selecting floor(q) modes leaves a complementary threshold strictly below one. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

theorem gap_transfer {r ξ T Y B D E : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hξ : 2 ≤ ξ)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hi : (ξ^2-r^2)^2*T ≤ Y) (hy : Y ≤ 16*B + 16*ξ^2*D + 2*E) :
    ξ^2*T ≤ 64*B + 64*D + 8*E := by
  have hξ' : 1 ≤ ξ^2 := by nlinarith
  have h₁ : ξ^2/2 ≤ ξ^2-r^2 := by nlinarith
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ ξ^2/2) h₁ 2
  have h₃ := (mul_le_mul_of_nonneg_right h₂ hT).trans (hi.trans hy)
  apply le_of_mul_le_mul_left _ (show 0 < ξ^2 by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hξ' hB,mul_le_mul_of_nonneg_right hξ' hE]

theorem Patch.half_step {ψ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {q ξ B : ℝ}
    (hw : Patch w) (hψ : Test ψ) (hq : 0 ≤ q) (hξ : 2 ≤ ξ) (hB : 0 ≤ B)
    (hs : ∀ t ∈ Icc (0:ℝ) π, mass (row ξ ψ (travel t (helm q w))) ≤ B) :
    ξ^2 * mass (row ξ ψ (delta q w)) ≤ (64+2*π^2*q)*B +
      66*mass (row ξ (deriv ψ) (delta q w)) + 8*mass (row ξ (deriv (deriv ψ)) (delta q w)) := by
  let m := ⌊q⌋₊
  have hm : (m:ℝ) ≤ q := Nat.floor_le hq
  have hr : q-m ≤ 1 := by linarith [show q < (m:ℝ)+1 from Nat.lt_floor_add_one q]
  have hξ' : 0 ≤ ξ := by linarith
  have ht := (hw.delta_patch q).row_test ξ hψ
  have he := ht.tail_bound hm (ξ:=ξ) (by rw [abs_of_nonneg hξ']; linarith)
  have hb := (hw.delta_patch q).row_rhs q ξ hψ
  rw [hw.helm_delta] at hb
  have ha := (hw.helm_test q).delta_mass q ξ hψ hs
  have hd := gap_transfer (sub_nonneg.mpr hm) hr hξ (tail_nonneg _ _ _) hB
    (mass_nonneg (row ξ (deriv (deriv ψ)) (delta q w))) he
    (D:=mass (row ξ (deriv ψ) (delta q w))) (by linarith)
  have hc := hw.modal_sum_step hψ hξ' hm hB hs
  linarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ 2*π^2*B by positivity)]

#print axioms gap_transfer
#print axioms Patch.half_step
end Helmholtz.Instability.P1Strip
