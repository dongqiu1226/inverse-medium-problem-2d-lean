import CoAngularPower
import Helmholtz.P1S5Costs

/-!
Class C. Lemma 5.9, source/main.tex 3093–3099.
Scaling of the full Leibniz recurrence, including every angular derivative
up to the finite-order budget. In the n-th product only j<n occurs.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Real Finset Helmholtz.Concentration.MetricPair
set_option maxHeartbeats 1350000

def Lower (x : AngularJet) (n r : ℕ) (h α B : ℝ) :=
  ∀ j < n, ∀ q, j+q ≤ n+r → ‖x (j,q)‖ ≤ B*h^weight α j q

def Budget (x : AngularJet) (D : ℕ) (h α B : ℝ) :=
  ∀ j q, j+q ≤ D → ‖x (j,q)‖ ≤ B*h^weight α j q

variable {x : AngularJet} {h α B : ℝ} {D n r j k l : ℕ}

theorem Budget.lower (hx : Budget x D h α B) (hn : n+r ≤ D) :
    Lower x n r h α B :=
  fun j _ q hq => hx j q (hq.trans hn)

theorem Lower.shrink (hx : Lower x n r h α B)
    (hn : j ≤ n) (hl : l ≤ r) : Lower x j l h α B :=
  fun i hi q hq => hx i (by omega) q (by omega)

theorem power_bound (hh : 0 < h) (hB : 0 ≤ B) (k : ℕ)
    (hx : Lower x n r h α B) :
    ‖jetPower x k n r‖ ≤ powerCost B k n r*h^pweight α k n r := by
  induction k generalizing n r with
  | zero =>
    rw [jetPower,powerCost]
    split
    · rename_i he
      rcases he with ⟨rfl,rfl⟩
      simp [pweight]
    · rw [norm_zero]
      positivity
  | succ k ih =>
    rw [jetPower,powerCost,sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
    have hj' := mem_range.mp hj
    have hl' : l ≤ r := by have := mem_range.mp hl; omega
    exact power_step hh hj' hl' hB (hx j hj' (l+1) (by omega))
      (ih (hx.shrink (Nat.sub_le n (j+1)) (Nat.sub_le r l)))

#print axioms Budget.lower
#print axioms Lower.shrink
#print axioms power_bound
end Helmholtz.P1S5Flow
end
