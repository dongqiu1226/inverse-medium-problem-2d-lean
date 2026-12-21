import Helmholtz.P1S6NoEscape
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Helmholtz.P1S6Hamilton

/-! Lemma 6.3, lines 2513–2555. Class C. Global solvability for the augmented Hamilton equation via the classical maximal-flow theorem. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {J : (E →L[ℝ] ℝ) →L[ℝ] E} {q r : E → ℝ}
    {N C : ℝ} {L n : ℕ} {x : Phase E}

theorem force_sup (hj : ‖J‖ ≤ 1) (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ‖force J q x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := compact_diff hq hc 1
  refine ⟨C,hC,fun x => ?_⟩
  have hp := force_bound hj hq 0 x
  rw [norm_iteratedFDeriv_zero] at hp
  exact hp.trans (h 1 le_rfl _)

theorem field_size (hj : ‖J‖ ≤ 1) (hr : ContDiff ℝ ∞ r) (hrc : HasCompactSupport r)
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ x, ‖field J r q 1 x‖ ≤ K * ‖x‖ + B := by
  obtain ⟨B,hB,h⟩ := force_sup hj hr hrc
  obtain ⟨C,hC,g⟩ := force_sup hj hq hc
  refine ⟨2+C,B,by linarith,zero_le_one.trans hB,fun x => ?_⟩
  have hl := ((kinetic (E:=E)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right kinetic_le (norm_nonneg _))
  have hp := ((par (E:=E)).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) par_le)
  have hd : ‖drive J q 1 x‖ ≤ ‖x‖*C := by
    unfold drive scaled
    rw [one_pow,inv_one,one_smul,norm_smul]
    exact mul_le_mul hp (g x) (norm_nonneg _) (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hl (h x))) hd).trans_eq ?_)
  ring

theorem field_solution [FiniteDimensional ℝ E] (lee : LeeFlow (Phase E)) (hj : ‖J‖ ≤ 1)
    (hr : ContDiff ℝ ∞ r) (hrc : HasCompactSupport r)
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ∃ Φ : ℝ → Phase E → Phase E, ContDiff ℝ ∞ (Function.uncurry Φ) ∧
      (∀ x, Φ 0 x = x) ∧
      ∀ t x, HasDerivAt (fun s => Φ s x) (field J r q 1 (Φ t x)) t := by
  obtain ⟨K,B,hK,hB,h⟩ := field_size hj hr hrc hq hc
  exact solve_linear lee (field_smooth hr hq J 1) hK hB h

#print axioms force_sup
#print axioms field_size
#print axioms field_solution
end Helmholtz.Instability.P1Flow

