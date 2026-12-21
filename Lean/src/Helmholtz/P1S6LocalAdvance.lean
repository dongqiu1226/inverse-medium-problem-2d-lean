import Helmholtz.P1S6StripEnergy
import Helmholtz.P1S6AdvanceStep

/-! Section 6. Localized forward propagation under a small initial section bound. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

theorem Patch.local_advance {ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {X A q ξ M B r : ℝ}
    (N : ℕ) (hw : Patch w) (hψ : Test ψ) (hχ : Test χ)
    (hX : 1 ≤ X) (hA : 0 ≤ A) (hx : X ≤ ξ^2) (hy : ξ^2 ≤ A*X)
    (hq : 0 ≤ q) (hξ : 2 ≤ ξ) (he : Elliptic q ξ X (tsupport (deriv χ)))
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hr : r ∈ Icc (0:ℝ) π)
    (hi : ∀ j ≤ 2*N, mass (row ξ (jet ψ j) (mask χ w)) ≤ B)
    (hp : ∀ t ∈ Icc (0:ℝ) π, ∀ j l, j+l ≤ 4*N+2 →
      mass (row ξ (jet ψ j) (mask (jet χ l) (travel t (helm q w)))) ≤ B)
    (hb : ∀ t ∈ Icc (0:ℝ) π, ∀ j l, j+l ≤ 4*N+2 →
      energy X (row ξ (jet ψ j) (mask (jet χ l) (travel t w))) ≤ M) :
    X^N * mass (row ξ ψ (travel r (mask χ w))) ≤ 75^N *
      ((64+2*(π+ξ+q+1)^2*q) * (4 * (X^N * B) + 18 * ((90+16*A)^N * (X^N * B + M))) + M) := by
  have hx' : 0 < X := by linarith
  let T := 4 * (X^N * B) + 18 * ((90+16*A)^N * (X^N * B + M))
  have ht : 0 ≤ T := by unfold T; positivity
  have hs : Window ξ ψ (helm q (mask χ w)) (2*N) (T / X^N) := by
    intro i hi t h
    rw [(hw.masked hχ).travel_helm,travel_mask,le_div_iff₀ (pow_pos hx' _),mul_comm]
    apply (hw.travel_patch t).cutoff_residual N (hψ.jet_test i) hχ hX hA hy he hB hM
    · intro j l hl
      rw [jet_jet,← hw.travel_helm]
      exact hp t h _ _ (by omega)
    · intro j l hl
      rw [jet_jet]
      exact hb t h _ _ (by omega)
  have hw' : Window ξ ψ (mask χ w) (2*N) M := by
    intro i hi t h
    exact (mass_le_energy hX _).trans (hb t h i 0 (by omega))
  have hi' (j : ℕ) (hj : j ≤ 2*N) : mass (row ξ (jet ψ j) (mask χ w)) ≤ T / X^N := by
    apply (hi j hj).trans
    rw [le_div_iff₀ (pow_pos hx' N)]
    unfold T
    have hb' : 0 ≤ X^N*B := by positivity
    have hd : 0 ≤ (90+16*A)^N*(X^N*B+M) := by positivity
    linarith
  have hh := (hw.masked hχ).advance N hψ hq hξ
    (div_nonneg ht (pow_pos hx' _).le) hM hr hs hw' hi'
  have hv := weaken_scale (pow_pos hx' N) (pow_le_pow_left₀ hx'.le hx N)
    (by positivity) (by positivity) hh
  rw [mul_left_comm (X^N),mul_div_cancel₀ _ (pow_pos hx' _).ne'] at hv
  exact hv


def OnSection (ψ χ : ℝ → ℂ) (w : ℝ × ℝ → ℂ) (C : ℝ) :=
  ∀ x ∈ tsupport ψ, ∀ y ∈ tsupport χ, ‖w (x,y)‖ ≤ C

variable {ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {n j l : ℕ} {C : ℝ}

theorem Patch.section_mass (hw : Patch w) (hψ : Test ψ) (hχ : Test χ) (ξ : ℝ)
    (hs : OnSection ψ χ w C)
    (hj : j ≤ n) (hl : l ≤ n+1) :
    mass (row ξ (jet ψ j) (mask (jet χ l) w)) ≤ cost ψ χ n * C^2 := by
  have hh := hw.masked (hχ.jet_test l)
  have hf := hh.row_test ξ (hψ.jet_test j)
  have hi := (hχ.jet_test l).sq_integrable
  have hu : mass (row ξ (jet ψ j) (mask (jet χ l) w)) ≤
      (size (jet ψ j))^2 * C^2 * mass (jet χ l) := by
    unfold mass
    rw [← integral_const_mul]
    refine integral_mono hf.sq_integrable (hi.const_mul _) (fun y => ?_)
    have hb : ∀ x ∈ tsupport (jet ψ j),
        ‖mask (jet χ l) w (x,y)‖ ≤ C * ‖jet χ l y‖ := by
      intro x hx
      rw [mask,norm_mul,mul_comm]
      by_cases hy : jet χ l y = 0
      · simp [hy]
      exact mul_le_mul_of_nonneg_right (hs x (jet_support ψ j hx) y
        (jet_support χ l (subset_tsupport _ hy))) (norm_nonneg _)
    have he := pow_le_pow_left₀ (norm_nonneg _) (slice_bound ξ (hψ.jet_test j) hb) 2
    rw [mul_pow,mul_pow] at he
    exact he.trans_eq (by ring)
  apply hu.trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (budget_le ψ hj) (depth_le χ hl)
    (mass_nonneg _) (budget_nonneg _ _)) (sq_nonneg _)


#print axioms Patch.local_advance
#print axioms Patch.section_mass
end Helmholtz.Instability.P1Strip
