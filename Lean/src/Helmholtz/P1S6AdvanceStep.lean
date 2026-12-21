import Helmholtz.P1S6AdvanceModes

/-! Section 6. From one-section smallness to smallness at every forward section. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

theorem Patch.advance_step {ψ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {q ξ B t : ℝ}
    (hw : Patch w) (hψ : Test ψ) (hq : 0 ≤ q) (hξ : 2 ≤ ξ) (hB : 0 ≤ B)
    (ht : t ∈ Icc (0:ℝ) π) (h₀ : mass (row ξ ψ w) ≤ B) (h₁ : mass (row ξ (deriv ψ) w) ≤ B)
    (hs : ∀ t ∈ Icc (0:ℝ) π, mass (row ξ ψ (travel t (helm q w))) ≤ B) :
    ξ^2 * mass (row ξ ψ (travel t w)) ≤ (64+2*(π+ξ+q+1)^2*q)*B +
      66*mass (row ξ (deriv ψ) (travel t w)) + 8*mass (row ξ (deriv (deriv ψ)) (travel t w)) := by
  let m := ⌊q⌋₊
  have hm : (m:ℝ) ≤ q := Nat.floor_le hq
  have hr : q-m ≤ 1 := by linarith [show q < (m:ℝ)+1 from Nat.lt_floor_add_one q]
  have hξ' : 0 ≤ ξ := by linarith
  have htest := (hw.travel_patch t).row_test ξ hψ
  have he := htest.tail_bound hm (ξ:=ξ) (by rw [abs_of_nonneg hξ']; linarith)
  have hb := (hw.travel_patch t).row_rhs q ξ hψ
  rw [← hw.travel_helm] at hb
  have ha := hs t ht
  have hd := gap_transfer (sub_nonneg.mpr hm) hr hξ (tail_nonneg _ _ _) hB
    (mass_nonneg (row ξ (deriv (deriv ψ)) (travel t w))) he
    (D:=mass (row ξ (deriv ψ) (travel t w))) (by linarith)
  have hc := hw.advance_modal_sum hψ hξ' hm ht hB hs h₀ h₁
  linarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ 2*(π+ξ+q+1)^2*B by positivity)]


theorem Patch.advance {ψ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {q ξ B M t : ℝ}
    (N : ℕ) (hw : Patch w) (hψ : Test ψ) (hq : 0 ≤ q) (hξ : 2 ≤ ξ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (ht : t ∈ Icc (0:ℝ) π)
    (hp : Window ξ ψ (helm q w) (2*N) B) (hb : Window ξ ψ w (2*N) M)
    (hi : ∀ j ≤ 2*N, mass (row ξ (jet ψ j) w) ≤ B) :
    (ξ^2)^N * mass (row ξ ψ (travel t w)) ≤
      75^N * ((ξ^2)^N * ((64+2*(π+ξ+q+1)^2*q)*B) + M) := by
  have hh := window_iteration N (ξ^2) 66 8 ((64+2*(π+ξ+q+1)^2*q)*B) M
    (by nlinarith) (by norm_num) (by norm_num) (by positivity) hM
    (fun j => mass (row ξ (jet ψ j) (travel t w)))
    (fun j hj => hb j hj t ht)
    (fun j hj => hw.advance_step (hψ.jet_test j) hq hξ hB ht
      (hi j (by omega)) (hi (j+1) (by omega)) (hp j (by omega)))
  norm_num only [jet,show (1:ℝ)+66+8=75 by norm_num] at hh
  exact hh

#print axioms Patch.advance_step
#print axioms Patch.advance
end Helmholtz.Instability.P1Strip
