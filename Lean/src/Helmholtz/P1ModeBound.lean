import Helmholtz.P1ModeSum
import Helmholtz.P1OffBound

/-! Section 6, lines 2345–2388, C. Quantitative estimate from the
individual nonzero modes only. The cutoff error on Pu₀ need not vanish. -/
noncomputable section
open Finset
namespace Helmholtz.Instability.P1Off
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (P : Op X) (G Q : X →L[ℝ] X) (p q : Op X) (solve : ℤ → Op X → Op X)
  (u : X) (C : X →L[ℝ] Y) {K ε η : ℝ}

omit [NormedSpace ℝ X] in
theorem band_bound {i n : ℕ} (hi : i ≤ n) (f : ℤ → X) (hε : 0 ≤ ε)
    (h₀ : f 0 = 0) (h : ∀ a ∈ band (i+1), a ≠ 0 → ‖f a‖ ≤ ε) :
    ‖∑ a ∈ band (i+1), f a‖ ≤ (2*(n:ℝ)+3)*ε := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => ε) ?_).trans ?_)
  · intro a ha
    by_cases hz : a=0
    · rwa [hz,h₀,norm_zero]
    exact h a ha hz
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hε
  exact_mod_cast (show (band (i+1)).card ≤ 2*n+3 by rw [band,Int.card_Icc]; omega)

theorem mode_bound (hK : 1 ≤ K) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hs : ∀ a, solve a 0 = 0) (hQ : ∀ x, Q x = p x + q x)
    (h₁ : ‖G‖ ≤ K) (h₂ : ‖G.comp Q‖ ≤ K)
    (h₃ : ‖C‖ ≤ K) (h₄ : ‖C.comp Q‖ ≤ K) (n : ℕ) (ho : (n+1)%2=1)
    (hG : ∀ j ≤ n, P (G (source G (effective p q solve) u j)) =
      source G (effective p q solve) u j)
    (hcut : ∀ j ≤ n, ∀ a ∈ band (j+1), a ≠ 0 →
      ‖solve a (rhs p q solve j a) (P u)‖ ≤ η)
    (hout : ∀ j ≤ n, ∀ a ∈ band (j+1), a ≠ 0 → ∀ x,
      G (P (solve a (rhs p q solve j a) x)) = solve a (rhs p q solve j a) x)
    (hgreen : ∀ j ≤ n, ∀ a ∈ band (j+1), a ≠ 0 → ∀ x,
      C (P (solve a (rhs p q solve j a) x)) = 0)
    (hlocal : ∀ j ≤ n, ∀ i ≤ j, ∀ a ∈ band (i+1), a ≠ 0 →
      ‖modal_error P p q solve i a (series G (effective p q solve) u (j-i))‖ ≤ ε) :
    ‖C (Q (((G.comp Q)^n) u))‖ ≤ ((n:ℝ)+1)*K^(n+1)*
      (((n:ℝ)+1)*((2*(n:ℝ)+3)*ε) + (2*(n:ℝ)+3)*η) := by
  refine odd_bound P G Q (combo p q solve) (effective p q solve) u C hK
    (by positivity) (combo_zero p q solve) (effective_even p q solve hs)
    h₁ h₂ h₃ h₄ n ho hG (by positivity) ?_ ?_ ?_ ?_
  · intro j hj
    rw [combo_apply]
    apply band_bound hj _ hη
    · simp [mode_update]
    intro a ha hn
    rw [mode_update,if_neg hn]
    exact hcut j hj a ha hn
  · intro j hj x
    rw [combo_apply,map_sum,map_sum]
    refine sum_congr rfl fun a ha => ?_
    by_cases hn : a=0
    · simp [mode_update,hn]
    rw [mode_update,if_neg hn]
    exact hout j hj a ha hn x
  · intro j hj x
    rw [combo_apply,map_sum,map_sum]
    refine sum_eq_zero fun a ha => ?_
    by_cases hn : a=0
    · simp [mode_update,hn]
    rw [mode_update,if_neg hn]
    exact hgreen j hj a ha hn x
  intro j hj i hi
  rw [defect_sum P Q p q solve hs hQ]
  exact band_bound (hi.trans hj) _ hε (by simp [modal_error]) (hlocal j hj i hi)

#print axioms band_bound
#print axioms mode_bound
end Helmholtz.Instability.P1Off
