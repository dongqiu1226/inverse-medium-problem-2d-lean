import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Lemma 6.2, lines 2462–2489. Class C. Finitely many ordered and unordered contributions, with a common threshold independent of measurement labels. -/
namespace Helmholtz.Instability.P1HS.Cone

theorem remove_bad {I ι : Type} (N h : I → ℝ) (hh : ∀ i, 0 < h i)
    (f : ι → I → ℂ) (P : ι → Prop) [DecidablePred P] (j : ℕ)
    (hf : ∀ l, ¬ P l → ∃ C : ℝ, 1 ≤ C ∧ ∀ i, C ≤ N i → ‖f l i‖ ≤ C*h i^j)
    (S : Finset ι) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, C ≤ N i →
      ‖(∑ l ∈ S, f l i) - ∑ l ∈ S.filter P, f l i‖ ≤ C*h i^j := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,le_rfl,fun i _ => ?_⟩
    simpa only [Finset.filter_empty,Finset.sum_empty,sub_zero,norm_zero,one_mul]
      using (pow_nonneg (hh i).le j)
  | @insert l S hl ih =>
    obtain ⟨C,hC,hS⟩ := ih
    by_cases hp : P l
    · refine ⟨C,hC,fun i hi => ?_⟩
      have he : l ∉ S.filter P := fun h => hl (Finset.mem_filter.mp h).1
      rw [Finset.sum_insert hl,Finset.filter_insert,if_pos hp,Finset.sum_insert he,
        add_sub_add_left_eq_sub]
      exact hS i hi
    obtain ⟨D,hD,hL⟩ := hf l hp
    refine ⟨D+C,by linarith,fun i hi => ?_⟩
    rw [Finset.sum_insert hl,Finset.filter_insert,if_neg hp,add_sub_assoc,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hL i (by linarith)) (hS i (by linarith)))

#print axioms remove_bad
end Helmholtz.Instability.P1HS.Cone

