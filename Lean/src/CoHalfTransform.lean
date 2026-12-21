import CoOrbitAddition

/-! Lemma 5.9, lines 3034–3039. The root is not assumed to exist.
Conjugation is checked on integer orbits before continuation to one half. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


variable {I : Type*}

def reflect (x : State I) : State I := fun i ↦ conj (x i)

theorem reflect_twice (x : State I) : reflect (reflect x) = x := by
  funext i
  simp [reflect]

theorem actsPolynomially.comp {A B : State I → State I}
    (ha : actsPolynomially A) (hb : actsPolynomially B) : actsPolynomially (A ∘ B) :=
  fun g hg ↦ ha _ (hb g hg)

variable (A B : Equiv.Perm (State I)) {N : I → ℕ}

theorem intertwine_nat (hc : ∀ x, reflect (A x) = B (reflect x))
    (x : State I) (n : ℕ) :
    reflect (((A ∘ B)^[n]) x) = B (((A ∘ B)^[n]) (B.symm (reflect x))) := by
  have hb (y : State I) : reflect (B y) = A (reflect y) := by
    have hh := congrArg reflect (hc (reflect y))
    rw [reflect_twice,reflect_twice] at hh
    exact hh.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    simp only [Function.comp_apply,hc,hb,ih]

theorem intertwine_half (hp : actsPolynomially B) (hk : killed (A ∘ B) N)
    (hc : ∀ x, reflect (A x) = B (reflect x)) (x : State I) :
    reflect (orbit (A ∘ B) N (1/2) x) =
      B (orbit (A ∘ B) N (1/2) (B.symm (reflect x))) := by
  funext i
  have h₁ := (orbit_poly (A ∘ B) N x i).conjugate
  have h₂ := hp _ (orbit_poly (A ∘ B) N (B.symm (reflect x))) i
  have he : (fun t ↦ conj (orbit (A ∘ B) N (conj t) x i)) =
      fun t ↦ B (orbit (A ∘ B) N t (B.symm (reflect x))) i := by
    apply h₁.ext_nat h₂
    intro n
    simp only [map_natCast,orbit_nat hk]
    exact congrFun (intertwine_nat A B hc x n) i
  simpa [reflect,map_ofNat] using congrFun he (1/2)

def halfEquiv (hp : actsPolynomially (A ∘ B)) (hk : killed (A ∘ B) N) :
    Equiv.Perm (State I) where
  toFun := orbit (A ∘ B) N (1/2)
  invFun := orbit (A ∘ B) N (-(1/2))
  left_inv := (orbit_equiv hp hk _).1
  right_inv := (orbit_equiv hp hk _).2

/-- S is the half iterate after the inverse of B. -/
def splitMap (hp : actsPolynomially (A ∘ B)) (hk : killed (A ∘ B) N) :=
  B.symm.trans (halfEquiv A B hp hk)

theorem split_identities (ha : actsPolynomially A) (hb : actsPolynomially B)
    (hk : killed (A ∘ B) N) (hc : ∀ x, reflect (A x) = B (reflect x)) :
    let S := splitMap A B (ha.comp hb) hk
    (∀ x, reflect (S x) = S.symm (reflect x)) ∧
    (∀ x, S x = A (S.symm (B.symm x))) ∧ (∀ x, S x = B.symm (S.symm (A x))) := by
  let C := halfEquiv A B (ha.comp hb) hk
  let S := splitMap A B (ha.comp hb) hk
  have hs (x : State I) : S (B x) = C x := by
    change C (B.symm (B x)) = _
    rw [B.symm_apply_apply]
  have hs' (x : State I) : S (B (S x)) = A x := by
    rw [hs]
    change orbit (A ∘ B) N (1/2) (orbit (A ∘ B) N (1/2) (B.symm x)) = _
    rw [orbit_half (ha.comp hb) hk,Function.comp_apply,B.apply_symm_apply]
  have hr (x : State I) : S.symm (A x) = B (S x) := by
    rw [← hs',S.symm_apply_apply]
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := B.surjective x
    have he : reflect (B y) = A (reflect y) := by
      simpa only [reflect_twice] using (congrArg reflect (hc (reflect y))).symm
    change reflect (S (B y)) = S.symm (reflect (B y))
    rw [hs,he,hr]
    exact intertwine_half A B hb hk hc y
  · intro x
    change S x = A (S.symm (B.symm x))
    rw [← hs',S.apply_symm_apply,B.apply_symm_apply]
  intro x
  change S x = B.symm (S.symm (A x))
  rw [hr,B.symm_apply_apply]

#print axioms reflect_twice
#print axioms actsPolynomially.comp
#print axioms intertwine_nat
#print axioms intertwine_half
#print axioms split_identities
end Helmholtz.Concentration.MetricPair
end
