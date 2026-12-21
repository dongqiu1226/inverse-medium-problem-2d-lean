import CoJetWeight

/-! Paper 3030–3058. The interpolated maps still have triangular increments.
Each increment can be evaluated using any completion of a lower order prefix. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


variable {I : Type*} {w : I → ℕ} {T : State I → State I}

theorem interpolate_increment (ht : triangular w T) (i : I) (n : ℕ) (z : ℂ) :
    Weighted w (w i)
      (fun x ↦ (interpolant T (fun y ↦ y i) x n).eval z - x i) := by
  have hd (j : ℕ) : Weighted w (w i) (((diffOp T)^[j+1]) (fun y ↦ y i)) := by
    induction j with
    | zero => exact ht i
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (ih.reduction ht).2.weaken (Nat.sub_le _ _)
  induction n with
  | zero =>
    simp only [interpolant,Polynomial.eval_C,sub_self]
    exact (Weighted.const (w:=w) 0).weaken (Nat.zero_le _)
  | succ n ih =>
    simp only [interpolant,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C]
    simp_rw [show ∀ a b c : ℂ, a+b-c = a-c+b from fun a b c ↦ by ring]
    exact ih.add (((Weighted.const (w:=w) ((newton (n+1)).eval z)).mul (hd n)).weaken (by omega))

theorem triangular.orbit (ht : triangular w T) (z : ℂ) :
    triangular w (Helmholtz.Concentration.MetricPair.orbit T (fun i ↦ w i+1) z) :=
  fun i ↦ interpolate_increment ht i _ z

theorem Weighted.locality {f : State I → ℂ} {n : ℕ} (hf : Weighted w n f)
    {x y : State I} (he : ∀ i, w i < n → x i = y i) : f x = f y := by
  induction hf with
  | const c => rfl
  | coord i => exact he i (by omega)
  | weaken _ h ih => exact ih (fun i hi ↦ he i (by omega))
  | add _ _ ih jh => exact congrArg₂ (· + ·) (ih he) (jh he)
  | mul _ _ ih jh =>
    exact congrArg₂ (· * ·) (ih (fun i hi ↦ he i (by omega)))
      (jh (fun i hi ↦ he i (by omega)))

theorem triangular.lower (ht : triangular w T) (i : I) {x y : State I}
    (he : ∀ j, w j < w i → x j = y j) : T x i - x i = T y i - y i :=
  (ht i).locality he

theorem triangular.inverse_lower {A : Equiv.Perm (State I)} (ha : triangular w A)
    (i : I) {x y : State I} (he : ∀ j, w j < w i → x j = y j) :
    A.symm x i - x i = A.symm y i - y i := by
  suffices h : ∀ n : ℕ, ∀ j, w j ≤ n → w j ≤ w i →
      A.symm x j - x j = A.symm y j - y j from h _ i le_rfl le_rfl
  intro n
  induction n with
  | zero =>
    intro j hj _
    have hh := ha.lower j (x:=A.symm x) (y:=A.symm y) (fun l hl ↦ by omega)
    rw [A.apply_symm_apply,A.apply_symm_apply] at hh
    linear_combination -hh
  | succ n ih =>
    intro j hj hi
    have hh := ha.lower j (x:=A.symm x) (y:=A.symm y) (fun l hl ↦ by
      have hb := ih l (by omega) (by omega)
      rw [he l (by omega)] at hb
      linear_combination hb)
    rw [A.apply_symm_apply,A.apply_symm_apply] at hh
    linear_combination -hh

#print axioms interpolate_increment
#print axioms triangular.orbit
#print axioms Weighted.locality
#print axioms triangular.lower
#print axioms triangular.inverse_lower
end Helmholtz.Concentration.MetricPair
end
