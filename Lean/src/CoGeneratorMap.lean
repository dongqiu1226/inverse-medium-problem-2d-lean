import CoAngularFlow

/-! Lemma 5.9, lines 3030–3039 and 3102. Apply the square root construction
to actual angular jets. Both the sign and the factor one half at order one are derived. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


def pairAction (a : GeneratorData) :=
  splitMap (action a) (action (barData a))
    ((action_tri a).poly.comp (action_tri (barData a)).poly)
    (((action_tri a).comp (action_tri (barData a))).nilpotent)

theorem pair_identities (a : GeneratorData) :
    let A := action a
    let B := action (barData a)
    let S := pairAction a
    (∀ x, reflect (S x) = S.symm (reflect x)) ∧
    (∀ x, S x = A (S.symm (B.symm x))) ∧
    (∀ x, S x = B.symm (S.symm (A x))) :=
  split_identities (action a) (action (barData a)) (action_tri a).poly
    (action_tri (barData a)).poly
    ((action_tri a).comp (action_tri (barData a))).nilpotent (action_star a)

theorem pair_tri (a : GeneratorData) : triangular order (pairAction a) :=
  (((action_tri a).comp (action_tri (barData a))).orbit (1/2)).comp (inverse_tri _)

theorem factor_pair (a : GeneratorData) (x : AngularJet) :
    pairAction a (action (barData a) (pairAction a x)) = action a x := by
  let S := pairAction a
  have he : S x = (action (barData a)).symm (S.symm (action a x)) :=
    (pair_identities a).2.2 x
  change S (action (barData a) (S x)) = _
  rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem pair_first (a : GeneratorData) (x : AngularJet) (r : ℕ) :
    pairAction a x (0,r) = x (0,r) + (a 0 r - conj (a 0 r))/2 := by
  have he := (pair_tri a).lower (0,r)
    (x:=action (barData a) (pairAction a x)) (y:=x) (fun j hj ↦ by
      have h : order j < 0 := hj
      exact (Nat.not_lt_zero _ h).elim)
  rw [factor_pair,first_action,first_action] at he
  unfold barData at he
  linear_combination -he / 2

theorem pair_first_inverse (a : GeneratorData) (x : AngularJet) (r : ℕ) :
    (pairAction a).symm x (0,r) = x (0,r) - (a 0 r - conj (a 0 r))/2 := by
  have hh := pair_first a ((pairAction a).symm x) r
  rw [Equiv.apply_symm_apply] at hh
  linear_combination -hh

#print axioms pair_identities
#print axioms pair_tri
#print axioms factor_pair
#print axioms pair_first
#print axioms pair_first_inverse
end Helmholtz.Concentration.MetricPair
end
