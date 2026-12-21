import Helmholtz.P1S6HalfStep

/-! Section 6. Arbitrary finite iteration with explicit constants. No frequency-dependent
upper bound on the number of guided modes is needed. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

theorem window_iteration (N : ℕ) (X a b B M : ℝ) (hX : 1 ≤ X)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (D : ℕ → ℝ)
    (h₀ : ∀ j ≤ 2*N, D j ≤ M)
    (hs : ∀ j, j+2 ≤ 2*N → X*D j ≤ B + a*D (j+1) + b*D (j+2)) :
    X^N*D 0 ≤ (1+a+b)^N * (X^N * B + M) := by
  have hx : 0 ≤ X := by linarith
  induction N generalizing D with
  | zero =>
    simpa using (show D 0 ≤ B+M by linarith [h₀ 0 (by simp)])
  | succ n ih =>
    let V := (1+a+b)^n*(X^n*B+M)
    have hi (s : ℕ) (h : s ≤ 2) : X^n*D s ≤ V := by
      have hh := ih (fun j => D (s+j)) (fun j hj => h₀ _ (by omega))
        (fun j hj => hs _ (by omega))
      simpa only [Nat.add_zero] using hh
    have h₁ : X^n*B ≤ V :=
      (le_add_of_nonneg_right hM).trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (show 1 ≤ 1+a+b by linarith)))
    have h₂ : V ≤ (1+a+b)^n * (X^(n+1)*B+M) :=
      mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX (Nat.le_succ n)) hB) M)
        (by positivity)
    calc
      X^(n+1) * D 0 = X^n*(X*D 0) := by ring
      _ ≤ X^n*(B + a*D 1 + b*D 2) :=
        mul_le_mul_of_nonneg_left (hs 0 (by omega)) (by positivity)
      _ = X^n*B + a*(X^n*D 1) + b*(X^n*D 2) := by ring
      _ ≤ V + a*V + b*V := add_le_add
        (add_le_add h₁ (mul_le_mul_of_nonneg_left (hi 1 (by decide)) ha))
        (mul_le_mul_of_nonneg_left (hi 2 (by decide)) hb)
      _ = (1+a+b)*V := by ring
      _ ≤ (1+a+b)*((1+a+b)^n * (X^(n+1)*B+M)) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring

def jet (ψ : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => ψ
  | n+1 => deriv (jet ψ n)

theorem Test.jet_test {ψ : ℝ → ℂ} (hψ : Test ψ) (n : ℕ) : Test (jet ψ n) := by
  induction n with
  | zero => exact hψ
  | succ n ih => exact ih.d

#print axioms window_iteration
#print axioms Test.jet_test
end Helmholtz.Instability.P1Strip
