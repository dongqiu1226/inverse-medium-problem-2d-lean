import Helmholtz.P1S6Advance

/-! Section 6. Uniform summation of the one-sided estimates on all selected modes. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {q ξ t B : ℝ} {m j : ℕ}

theorem Patch.advance_mode (hw : Patch w) (hψ : Test ψ) (hξ : 0 ≤ ξ) (hj : (j:ℝ) < q)
    (ht : t ∈ Icc (0:ℝ) π) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ s ∈ Icc (0:ℝ) π, ‖moment (row ξ ψ (travel s (helm q w))) (mode q j)‖ ≤ R)
    (h₀ : ‖moment (row ξ ψ w) (mode q j)‖ ≤ R)
    (h₁ : ‖moment (row ξ (deriv ψ) w) (mode q j)‖ ≤ R) :
    ξ * ‖moment (row ξ ψ (travel t w)) (mode q j)‖ ≤
      R*(π+ξ+q+1) + ‖moment (row ξ (deriv ψ) (travel t w)) (mode q j)‖ := by
  have he : ContDiff ℝ ∞ (mode q j) := ladder_smooth _ _
  have hh := (hw.modal_test he).advance hψ hξ (sub_nonneg.mpr hj.le) ht hR
    (fun s h => by rw [← hw.modal_helm hj,(hw.helm_test q).slide_modal ξ hψ]; exact hs s h)
  simp_rw [hw.slide_modal ξ hψ,hw.slide_modal ξ hψ.d,
    show travel 0 w = w by funext z; simp [travel]] at hh
  linarith [mul_le_mul_of_nonneg_left h₀ (add_nonneg hξ (sub_nonneg.mpr hj.le)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hR]

theorem Patch.advance_portion (hw : Patch w) (hψ : Test ψ) (hξ : 0 ≤ ξ)
    (hm : (m:ℝ) ≤ q) (hj : j < m) (ht : t ∈ Icc (0:ℝ) π) (hB : 0 ≤ B)
    (hs : ∀ s ∈ Icc (0:ℝ) π, mass (row ξ ψ (travel s (helm q w))) ≤ B)
    (h₀ : mass (row ξ ψ w) ≤ B) (h₁ : mass (row ξ (deriv ψ) w) ≤ B) :
    ξ^2 * portion (row ξ ψ (travel t w)) (mode q j) ≤ 2*(π+ξ+q+1)^2*B +
      2 * portion (row ξ (deriv ψ) (travel t w)) (mode q j) := by
  have hlt : (j:ℝ) < m := by exact_mod_cast hj
  have hp := mode_pos (hlt.trans_le hm)
  have hh := hw.advance_mode hψ hξ (hlt.trans_le hm) ht (Real.sqrt_nonneg _)
    (fun s h => (((hw.helm_test q).travel_patch s).row_test ξ hψ).moment_bound hm hj (hs s h))
    ((hw.row_test ξ hψ).moment_bound hm hj h₀) ((hw.row_test ξ hψ.d).moment_bound hm hj h₁)
  let a := Real.sqrt (B * pair (mode q j) (mode q j))
  let b := ‖moment (row ξ (deriv ψ) (travel t w)) (mode q j)‖
  let c := π+ξ+q+1
  have hc : a^2 = B * pair (mode q j) (mode q j) :=
    Real.sq_sqrt (mul_nonneg hB hp.le)
  have hu := pow_le_pow_left₀ (mul_nonneg hξ (norm_nonneg _)) hh 2
  have hd : (a*c+b)^2 ≤ 2*c^2*(B*pair (mode q j) (mode q j)) + 2*b^2 := by
    rw [← hc]
    nlinarith [sq_nonneg (a*c-b)]
  have h := hu.trans hd
  rw [mul_pow] at h
  unfold portion
  field_simp
  unfold b c at h
  linarith

theorem Patch.advance_modal_sum (hw : Patch w) (hψ : Test ψ) (hξ : 0 ≤ ξ)
    (hm : (m:ℝ) ≤ q) (ht : t ∈ Icc (0:ℝ) π) (hB : 0 ≤ B)
    (hs : ∀ s ∈ Icc (0:ℝ) π, mass (row ξ ψ (travel s (helm q w))) ≤ B)
    (h₀ : mass (row ξ ψ w) ≤ B) (h₁ : mass (row ξ (deriv ψ) w) ≤ B) :
    ξ^2 * mass (row ξ ψ (travel t w)) ≤ ξ^2 * tail q m (row ξ ψ (travel t w)) +
      m * (2*(π+ξ+q+1)^2*B) + 2 * mass (row ξ (deriv ψ) (travel t w)) := by
  have hh := Finset.sum_le_sum (s:=Finset.range m) (fun j hj =>
    hw.advance_portion hψ hξ hm (Finset.mem_range.mp hj) ht hB hs h₀ h₁)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,← Finset.mul_sum] at hh
  have hh' := (hw.travel_patch t).row_test ξ hψ
  have ht' := (hw.travel_patch t).row_test ξ hψ.d
  rw [hh'.parseval hm,mul_add]
  linarith [ht'.sum_le hm]

#print axioms Patch.advance_mode
#print axioms Patch.advance_portion
#print axioms Patch.advance_modal_sum
end Helmholtz.Instability.P1Strip
