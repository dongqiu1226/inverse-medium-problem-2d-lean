import Helmholtz.P1S6OuterStep

/-! Section 6. Finite two-index iteration with a joint derivative budget. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

theorem mixed_iteration (N : ℕ) (X A B M : ℝ) (hX : 1 ≤ X)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (D : ℕ → ℕ → ℝ)
    (h₀ : ∀ j l, j+l ≤ 2*N → D j l ≤ M)
    (hs : ∀ j l, j+l+2 ≤ 2*N → X*D j l ≤
      16*B + 16*A*D (j+1) l + 2*D (j+2) l + 64*D j (l+1) + 8*D j (l+2)) :
    X^N*D 0 0 ≤ (90+16*A)^N * (X^N * B + M) := by
  let C := 90+16*A
  have hx : 0 ≤ X := by linarith
  have hc : 1 ≤ C := by unfold C; linarith
  have hc' : 0 ≤ C := by linarith
  suffices ∀ n j l : ℕ, j+l+2*n ≤ 2*N →
      X^n * D j l ≤ C^n * (X^n * B + M) from this N 0 0 (by omega)
  intro n
  induction n with
  | zero =>
    intro j l h
    simpa using (show D j l ≤ B+M by linarith [h₀ j l (by omega)])
  | succ n ih =>
    intro j l h
    let V := C^n*(X^n*B+M)
    have hu : X^n*B ≤ V :=
      (le_add_of_nonneg_right hM).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc))
    have hv : V ≤ C^n * (X^(n+1)*B+M) :=
      mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX (Nat.le_succ n)) hB) M)
        (by positivity)
    have h₁ : X^n * D (j+1) l ≤ V := ih _ _ (by omega)
    have h₂ : X^n * D (j+2) l ≤ V := ih _ _ (by omega)
    have h₃ : X^n * D j (l+1) ≤ V := ih _ _ (by omega)
    have h₄ : X^n * D j (l+2) ≤ V := ih _ _ (by omega)
    have hh := mul_le_mul_of_nonneg_left (hs j l (by omega)) (pow_nonneg hx n)
    calc
      X^(n+1) * D j l ≤ (90+16*A)*V := by
        rw [pow_succ]
        linarith [mul_le_mul_of_nonneg_left h₁ hA]
      _ ≤ C*(C^n * (X^(n+1)*B+M)) := mul_le_mul_of_nonneg_left hv hc'
      _ = _ := by ring

theorem Patch.outer_iterate {ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {X A q ξ M B : ℝ}
    (N : ℕ) (hw : Patch w) (hψ : Test ψ) (hχ : Test χ)
    (hX : 1 ≤ X) (hA : 0 ≤ A) (hξ : ξ^2 ≤ A * X)
    (he : Elliptic q ξ X (tsupport χ)) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hp : ∀ j l, j+l ≤ 2*N → mass (row ξ (jet ψ j) (mask (jet χ l) (helm q w))) ≤ B)
    (hb : ∀ j l, j+l ≤ 2*N → energy X (row ξ (jet ψ j) (mask (jet χ l) w)) ≤ M) :
    X^N * energy X (row ξ ψ (mask χ w)) ≤ (90+16*A)^N * (X^N * B + M) := by
  apply mixed_iteration N X A B M hX hA hB hM
    (fun j l => energy X (row ξ (jet ψ j) (mask (jet χ l) w))) hb
  intro j l h
  have hu : Elliptic q ξ X (tsupport (jet χ l)) := fun y hy => he y (jet_support χ l hy)
  have ht := hw.outer_step (hψ.jet_test j) (hχ.jet_test l) hX hA hξ hu
  refine ht.trans ?_
  dsimp only [jet]
  linarith [hp j l (by omega)]

#print axioms mixed_iteration
#print axioms Patch.outer_iterate
end Helmholtz.Instability.P1Strip
