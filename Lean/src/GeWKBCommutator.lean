import GeWKBPatchSize

/-!
Lemma 5.2, lines 1526–1527. Classification C.
The bound applies in the whole transition annulus. At most one
derivative of the difference of the two fields enters the cost.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {χ n : ScalarField} {u v : IncidentField} {x : Plane} {H P M E ε k : ℝ}

def patchCost (H P M E : ℝ) := E + 2*H*M + 4*H*(P+2)*M

theorem cross_bound {X : ℝ} (hH : 0 ≤ H)
    (hχ : ∀ i, |dirOne χ x i| ≤ H) (hu : ∀ i, ‖dirOne u x i‖ ≤ X) :
    ‖crossDerivative χ u x‖ ≤ 2*H*X := by
  have hh (i : Fin 2) : ‖((dirOne χ x i : ℝ) : ℂ)*dirOne u x i‖ ≤ H*X := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hχ i) (hu i) (norm_nonneg _) hH
  rw [crossDerivative,Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add (hh 0) (hh 1)).trans_eq (by ring))

theorem patch_bound (hχ : LocalC χ x) (hu : LocalC u x) (hv : LocalC v x)
    (h₀ : negativeHelmholtz n k v x = 0)
    (h₁ : ‖negativeHelmholtz n k u x‖ ≤ E*ε)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (h₂ : |χ x| ≤ 1) (h₃ : |laplace χ x| ≤ H) (h₄ : ∀ i, |dirOne χ x i| ≤ H)
    (h₅ : ‖u x-v x‖ ≤ 2*M*ε^3)
    (h₆ : ∀ i, ‖dirOne u x i - dirOne v x i‖ ≤ (P+2)*M*ε) :
    ‖negativeHelmholtz n k (patch χ u v) x‖ ≤ patchCost H P M E*ε := by
  have hz : ε^3 ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.le hε₁ (by decide : 1 ≤ (3:ℕ))
  have hw := h₅.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have hg (i : Fin 2) : ‖dirOne (fun z ↦ u z-v z) x i‖ ≤ (P+2)*M*ε := by
    rw [dirOne_sub hu hv]
    exact h₆ i
  have hh := cross_bound hH h₄ hg
  rw [negative_patch hχ hu hv h₀]
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num]
  have hi := (mul_le_of_le_one_left (norm_nonneg _) h₂).trans h₁
  have hj := mul_le_mul h₃ hw (norm_nonneg _) hH
  exact (add_le_add hi (add_le_add hj
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)))).trans_eq
    (by unfold patchCost; ring)

#print axioms cross_bound
#print axioms patch_bound
end Helmholtz.Paper.WKB
end
