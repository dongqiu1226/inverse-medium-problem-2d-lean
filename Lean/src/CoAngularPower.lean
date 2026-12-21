import CoJetGroup

/-! Paper 3022–3025, 3093–3097. The index (j,r) stores the r-th angular
derivative at order λ^(j+1). The first factor in every power carries positive order. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


abbrev Index := ℕ × ℕ
abbrev AngularJet := State Index
abbrev GeneratorData := ℕ → ℕ → ℂ
def order (i : Index) := i.1

/-- Coefficient of λ^n in the r-th angular derivative of (∂θ u)^k. -/
def jetPower (x : AngularJet) : ℕ → ℕ → ℕ → ℂ
  | 0, n, r => if n = 0 ∧ r = 0 then 1 else 0
  | k+1, n, r =>
      ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range (r+1),
        (r.choose l : ℂ) * x (j,l+1) * jetPower x k (n-(j+1)) (r-l)

theorem Weighted.sum {I L : Type*} {w : I → ℕ} {n : ℕ} {s : Finset L}
    {f : L → State I → ℂ} (hf : ∀ i ∈ s, Weighted w n (f i)) :
    Weighted w n (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Weighted.const (w:=w) 0).weaken (Nat.zero_le _)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun l hl ↦ hf l (Finset.mem_insert_of_mem hl)))

theorem Weighted.scale {I : Type*} {w : I → ℕ} {n : ℕ} {f : State I → ℂ}
    (hf : Weighted w n f) (c : ℂ) : Weighted w n (fun x ↦ c * f x) :=
  ((Weighted.const (w:=w) c).mul hf).weaken (by omega)

theorem power_weight (k n r : ℕ) :
    Weighted order n (fun x ↦ jetPower x k n r) := by
  induction k generalizing n r with
  | zero =>
    simp only [jetPower]
    exact (Weighted.const (w:=order) _).weaken (Nat.zero_le _)
  | succ k ih =>
    simp only [jetPower]
    apply Weighted.sum
    intro j hj
    apply Weighted.sum
    intro l _
    have hlt := Finset.mem_range.mp hj
    apply (((Weighted.coord (w:=order) (j,l+1)).scale (r.choose l : ℂ)).mul
      (ih (n-(j+1)) (r-l))).weaken
    simp only [order]
    omega

theorem power_vanish (x : AngularJet) {k n : ℕ} (hk : n < k) (r : ℕ) :
    jetPower x k n r = 0 := by
  induction k generalizing n r with
  | zero => omega
  | succ k ih =>
    rw [jetPower]
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro l hl
    have := Finset.mem_range.mp hj
    rw [ih (n:=n-(j+1)) (by omega),mul_zero]

theorem power_star (x : AngularJet) (k n r : ℕ) :
    conj (jetPower x k n r) = jetPower (reflect x) k n r := by
  induction k generalizing n r with
  | zero => simp [jetPower]
  | succ k ih =>
    simp only [jetPower,map_sum,map_mul,map_natCast,ih,reflect]

#print axioms Weighted.sum
#print axioms Weighted.scale
#print axioms power_weight
#print axioms power_vanish
#print axioms power_star
end Helmholtz.Concentration.MetricPair
end
