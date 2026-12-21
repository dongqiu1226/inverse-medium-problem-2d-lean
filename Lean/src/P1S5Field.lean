import P1S5Power
import CoAngularFlow

/-!
Class C. Lemma 5.9, source/main.tex 3092–3104.
Generator data are evaluated at real arguments. The extra factor τ
occurs only on the generator. No gain is assumed on the incoming jet.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Real Finset Helmholtz.Concentration.MetricPair
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

def Gen (a : GeneratorData) (D : ℕ) (h α A τ : ℝ) :=
  ∀ k l, k+l ≤ D → ‖a k l‖ ≤ A*h^gweight α k l*τ

variable {a : GeneratorData} {x : AngularJet} {h α τ A B : ℝ} {D n r : ℕ}

theorem Gen.bar (ha : Gen a D h α A τ) : Gen (barData a) D h α A τ := by
  intro k l hkl
  simpa [barData] using ha k l hkl

theorem field_bound (hh : 0 < h) (hτ : 0 ≤ τ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : Gen a D h α A τ) (hn : n+r ≤ D) (hx : Lower x n r h α B) :
    ‖vectorField a x (n,r)‖ ≤ fieldCost A B n r*h^(weight α n r+1/2)*τ := by
  simp only [vectorField,fieldCost,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
  have hk' := mem_range.mp hk
  have hl' : l ≤ r := by have := mem_range.mp hl; omega
  exact field_step hh hl' hA hτ (ha k l (by omega))
    (power_bound hh hB k (hx.shrink le_rfl (Nat.sub_le r l)))

theorem uniform_field (hh : 0 < h) (hτ : 0 ≤ τ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : Gen a D h α A τ) (hx : Budget x D h α B) (hn : n+r ≤ D) :
    ‖vectorField a x (n,r)‖ ≤ cap D (fieldCost A B)*h^(weight α n r+1/2)*τ := by
  exact (field_bound hh hτ hA hB ha hn (hx.lower hn)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_cap (by omega : n ≤ D) (by omega : r ≤ D) _) (by positivity)) hτ)

#print axioms Gen.bar
#print axioms field_bound
#print axioms uniform_field
end Helmholtz.P1S5Flow
end
