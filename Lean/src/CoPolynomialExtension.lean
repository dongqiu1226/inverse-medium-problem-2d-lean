import CoNewtonOrbit

/-! Paper 3030–3035. Polynomial identities are continued from every nonnegative
integer. No analyticity in the angular variable is involved. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


def isPolynomial (g : ℂ → ℂ) : Prop := ∃ P : ℂ[X], ∀ z, P.eval z = g z

theorem isPolynomial.ext_nat {f g : ℂ → ℂ} (hf : isPolynomial f) (hg : isPolynomial g)
    (he : ∀ n : ℕ, f n = g n) : f = g := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  have h : P = Q := by
    by_contra hne
    have hn : P-Q ≠ 0 := sub_ne_zero.mpr hne
    have hsub : Set.range (fun n : ℕ ↦ (n : ℂ)) ⊆
        ((P-Q).roots.toFinset : Set ℂ) := by
      rintro _ ⟨n,rfl⟩
      rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots hn]
      simp [Polynomial.IsRoot,Polynomial.eval_sub,hP,hQ,he n]
    exact (Set.infinite_range_of_injective
      (Nat.cast_injective (R:=ℂ))) ((Finset.finite_toSet _).subset hsub)
  funext z
  rw [← hP,← hQ,h]

theorem isPolynomial.const (a : ℂ) : isPolynomial (fun _ ↦ a) :=
  ⟨Polynomial.C a,fun _ ↦ Polynomial.eval_C⟩

theorem isPolynomial.identity : isPolynomial (fun t ↦ t) :=
  ⟨Polynomial.X,fun _ ↦ Polynomial.eval_X⟩

theorem isPolynomial.add {f g : ℂ → ℂ} (hf : isPolynomial f) (hg : isPolynomial g) :
    isPolynomial (fun z ↦ f z + g z) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P+Q,fun z ↦ by rw [Polynomial.eval_add,hP,hQ]⟩

theorem isPolynomial.mul {f g : ℂ → ℂ} (hf : isPolynomial f) (hg : isPolynomial g) :
    isPolynomial (fun z ↦ f z * g z) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P*Q,fun z ↦ by rw [Polynomial.eval_mul,hP,hQ]⟩

theorem isPolynomial.comp {f g : ℂ → ℂ} (hf : isPolynomial f) (hg : isPolynomial g) :
    isPolynomial (fun z ↦ f (g z)) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P.comp Q,fun z ↦ by rw [Polynomial.eval_comp,hP,hQ]⟩

theorem isPolynomial.sum {ι : Type*} {s : Finset ι} {v : ι → ℂ → ℂ}
    (hv : ∀ i ∈ s, isPolynomial (v i)) :
    isPolynomial (fun z ↦ ∑ i ∈ s, v i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolynomial.const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj ↦ hv j (Finset.mem_insert_of_mem hj)))

theorem isPolynomial.conjugate {f : ℂ → ℂ} (hf : isPolynomial f) :
    isPolynomial (fun t ↦ conj (f (conj t))) := by
  obtain ⟨P,hP⟩ := hf
  refine ⟨P.map (starRingEnd ℂ),?_⟩
  intro t
  dsimp only
  rw [← hP,Polynomial.eval_map]
  simpa using (Polynomial.eval₂_at_apply (p := P) (starRingEnd ℂ) (conj t))

#print axioms isPolynomial.ext_nat
#print axioms isPolynomial.const
#print axioms isPolynomial.identity
#print axioms isPolynomial.add
#print axioms isPolynomial.mul
#print axioms isPolynomial.comp
#print axioms isPolynomial.sum
#print axioms isPolynomial.conjugate
end Helmholtz.Concentration.MetricPair
end
