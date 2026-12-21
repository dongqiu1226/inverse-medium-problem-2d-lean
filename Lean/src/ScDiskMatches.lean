import ScBornRows

/-!
Lemma 4.7, lines 1137–1157. The resolvent can have values
outside the observation disk. The column inequality is local;
the synthesis operator norm comparison uses only supported rows.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


variable {s r : RowFamily} {X Y : Synthesis} {L A : ℝ}

theorem represented_difference (hy : Represents Y s) (hx : Represents X r) :
    Represents (Y-X) (s-r) := by
  intro g
  filter_upwards [hy g,hx g,Lp.coeFn_sub (Y g) (X g)] with x h₁ h₂ h₃
  rw [ContinuousLinearMap.sub_apply,h₃,Pi.sub_apply,h₁,h₂,Pi.sub_apply,inner_sub_left]

theorem matches_difference (hy : rowMatches L s Y) (hx : rowMatches L r X) :
    rowMatches L (s-r) (Y-X) := by
  intro g
  filter_upwards [hy g,hx g,Lp.coeFn_sub (Y g) (X g)] with x h₁ h₂ h₃
  intro hb
  rw [ContinuousLinearMap.sub_apply,h₃,Pi.sub_apply,Pi.sub_apply,
    inner_sub_left,h₁ hb,h₂ hb]

theorem represented_bound (hx : Represents X r) (ha : 0 ≤ A) (hr : ColumnBound r A) :
    ‖X‖ ≤ A := by
  apply opNorm_le_bound _ ha
  intro g
  apply le_of_sq_le_sq _ (by positivity)
  rw [signal_energy,mul_pow]
  refine le_trans ?_ (hr g).2
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hx g] with x he
  rw [he,norm_inner_symm]

theorem matches_bound (hx : rowMatches L r X)
    (hr : boundedRow r) (hz : ∀ x, L < ‖x‖ → r x = 0) (ha : ‖X‖ ≤ A) :
    ColumnBound r A := by
  intro g
  have hi := column_integrable hr g
  have hn := (X.le_opNorm g).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hu := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [signal_energy,mul_pow] at hu
  refine ⟨hi,le_trans ?_ hu⟩
  apply integral_mono_ae hi (Lp.memLp (X g)).norm.integrable_sq
  filter_upwards [hx g] with x he
  by_cases hb : ‖x‖ ≤ L
  · rw [norm_inner_symm,he hb]
  rw [hz x (lt_of_not_ge hb),inner_zero_right,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact sq_nonneg _

def compareLow (P J Q Q₀ : Op) (X Y : Synthesis) :=
  (P.comp (Q.comp X)) - (J.comp (Q₀.comp Y))

theorem compare_low_identity (P J Q Q₀ : Op) (X Y : Synthesis) :
    compareLow P J Q Q₀ X Y =
      P.comp (Q.comp (X-Y)) + P.comp ((Q-Q₀).comp Y) +
        (P-J).comp (Q₀.comp Y) := by
  ext g : 1
  simp only [compareLow,comp_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply,map_sub]
  abel

theorem triple_bound {P Q : Op} {A B C : ℝ}
    (hp : ‖P‖ ≤ A) (hq : ‖Q‖ ≤ B) (hx : ‖X‖ ≤ C) :
    ‖P.comp (Q.comp X)‖ ≤ A*(B*C) := by
  exact (opNorm_comp_le _ _).trans (mul_le_mul hp
    ((opNorm_comp_le _ _).trans (mul_le_mul hq hx (norm_nonneg _)
      ((norm_nonneg _).trans hq))) (norm_nonneg _) ((norm_nonneg _).trans hp))

theorem compare_low_bound {P J Q Q₀ : Op} {A B C D F G : ℝ}
    (hp : ‖P‖ ≤ A) (hJ : ‖P-J‖ ≤ B) (hq : ‖Q‖ ≤ C) (h₀ : ‖Q₀‖ ≤ D)
    (he : ‖Q-Q₀‖ ≤ F) (hx : ‖X-Y‖ ≤ G) (hy : ‖Y‖ ≤ L) :
    ‖compareLow P J Q Q₀ X Y‖ ≤ A*(C*G) + A*(F*L) + B*(D*L) := by
  rw [compare_low_identity]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (triple_bound hp hq hx)
      (triple_bound hp he hy))) (triple_bound hJ h₀ hy))

#print axioms represented_difference
#print axioms matches_difference
#print axioms represented_bound
#print axioms matches_bound
#print axioms compare_low_identity
#print axioms triple_bound
#print axioms compare_low_bound

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
