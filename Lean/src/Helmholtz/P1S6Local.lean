import Helmholtz.P1S6Cutoff

/-! Section 6. Localized half-turn estimate in the original interior strip.
The equation and field are measured on the support of the vertical mask only. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

theorem weaken_scale {X Y d a b m : ℝ} (hX : 0 < X) (hY : X ≤ Y)
    (ha : 0 ≤ a) (hm : 0 ≤ m) (h : Y*d ≤ a*(Y*b+m)) :
    X*d ≤ a*(X*b+m) := by
  apply le_of_mul_le_mul_left _ (hX.trans_le hY)
  linarith [mul_le_mul_of_nonneg_left h hX.le,
    mul_le_mul_of_nonneg_left hY (mul_nonneg ha hm)]

theorem Patch.local_half_turn {ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {X A q ξ M B : ℝ}
    (N : ℕ) (hw : Patch w) (hψ : Test ψ) (hχ : Test χ)
    (hX : 1 ≤ X) (hA : 0 ≤ A) (hx : X ≤ ξ^2) (hy : ξ^2 ≤ A*X)
    (hq : 0 ≤ q) (hξ : 2 ≤ ξ) (he : Elliptic q ξ X (tsupport (deriv χ)))
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hp : ∀ t ∈ Icc (0:ℝ) π, ∀ j l, j+l ≤ 4*N+2 →
      mass (row ξ (jet ψ j) (mask (jet χ l) (travel t (helm q w)))) ≤ B)
    (hb : ∀ t ∈ Icc (0:ℝ) π, ∀ j l, j+l ≤ 4*N+2 →
      energy X (row ξ (jet ψ j) (mask (jet χ l) (travel t w))) ≤ M) :
    X^N * mass (row ξ ψ (delta q (mask χ w))) ≤ 75^N *
      ((64+2*π^2*q) * (4 * (X^N * B) + 18 * ((90+16*A)^N * (X^N * B + M))) + 4*M) := by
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
  have hh := (hw.masked hχ).half_turn N hψ hq hξ
    (div_nonneg ht (pow_pos hx' _).le) hM hs hw'
  have hv := weaken_scale (pow_pos hx' N) (pow_le_pow_left₀ hx'.le hx N)
    (by positivity) (by positivity) hh
  rw [mul_left_comm (X^N),mul_div_cancel₀ _ (pow_pos hx' _).ne'] at hv
  exact hv

#print axioms weaken_scale
#print axioms Patch.local_half_turn
end Helmholtz.Instability.P1Strip
