import CoHalfTransform

/-! Paper 3031–3033. A weighted degree filtration on jet coordinates.
The difference lowers degree even for products of many lower coefficients. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


variable {I : Type*}

/-- Weight of coordinate i is w i + 1. Thus there are no unknowns of degree zero. -/
inductive Weighted (w : I → ℕ) : ℕ → (State I → ℂ) → Prop
  | const (c : ℂ) : Weighted w 0 (fun _ ↦ c)
  | coord (i : I) : Weighted w (w i + 1) (fun x ↦ x i)
  | weaken {n m f} : Weighted w n f → n ≤ m → Weighted w m f
  | add {n f g} : Weighted w n f → Weighted w n g → Weighted w n (fun x ↦ f x + g x)
  | mul {n m f g} : Weighted w n f → Weighted w m g → Weighted w (n+m) (fun x ↦ f x * g x)

def triangular (w : I → ℕ) (T : State I → State I) : Prop :=
  ∀ i, Weighted w (w i) (fun x ↦ T x i - x i)

variable {w : I → ℕ} {T U : State I → State I} {n : ℕ} {f : State I → ℂ}

theorem Weighted.on_path (hf : Weighted w n f) {g : ℂ → State I} (hg : polyPath g) :
    isPolynomial (fun z ↦ f (g z)) := by
  induction hf with
  | const c => exact isPolynomial.const _
  | coord i => exact hg i
  | weaken _ _ ih => exact ih
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg

theorem triangular.coordinate (ht : triangular w T) (i : I) :
    Weighted w (w i+1) (fun x ↦ T x i) := by
  simpa only [sub_add_cancel] using
    ((ht i).weaken (Nat.le_succ _)).add (Weighted.coord (w:=w) i)

theorem triangular.poly (ht : triangular w T) : actsPolynomially T :=
  fun _ hg i ↦ (ht.coordinate i).on_path hg

theorem Weighted.subst (hf : Weighted w n f) (ht : triangular w T) :
    Weighted w n (fun x ↦ f (T x)) := by
  induction hf with
  | const c => exact Weighted.const _
  | coord i => exact ht.coordinate i
  | weaken _ h ih => exact ih.weaken h
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem triangular.comp (ht : triangular w T) (hu : triangular w U) :
    triangular w (T ∘ U) := by
  intro i
  simpa only [Function.comp_apply, sub_add_sub_cancel] using
    ((ht i).subst hu).add (hu i)

theorem Weighted.reduction (hf : Weighted w n f) (ht : triangular w T) :
    (n = 0 → diffOp T f = 0) ∧ Weighted w (n-1) (diffOp T f) := by
  induction hf with
  | const c =>
    have he : diffOp T (fun _ ↦ c) = 0 := by funext x; simp [diffOp]
    rw [he]
    exact ⟨fun _ ↦ rfl,Weighted.const (w:=w) 0⟩
  | coord i => exact ⟨by omega,ht i⟩
  | weaken _ h ih => exact ⟨fun he ↦ ih.1 (by omega),ih.2.weaken (by omega)⟩
  | @add n f g _ _ hf hg =>
    have he : diffOp T (fun x ↦ f x + g x) = fun x ↦ diffOp T f x + diffOp T g x := by
      funext x
      unfold diffOp
      ring
    rw [he]
    exact ⟨fun hn ↦ by funext x; simp [hf.1 hn,hg.1 hn],hf.2.add hg.2⟩
  | @mul n m f g hf hg ih jh =>
    have he : diffOp T (fun x ↦ f x * g x) =
        fun x ↦ diffOp T f x * g (T x) + f x * diffOp T g x := by
      funext x
      unfold diffOp
      ring
    rw [he]
    refine ⟨fun h ↦ by funext x; simp [ih.1 (by omega),jh.1 (by omega)],Weighted.add ?_ ?_⟩
    · by_cases h : n = 0
      · simp only [ih.1 h,Pi.zero_apply,zero_mul]
        exact (Weighted.const (w:=w) 0).weaken (Nat.zero_le _)
      exact (ih.2.mul (hg.subst ht)).weaken (by omega)
    by_cases h : m = 0
    · simp only [jh.1 h,Pi.zero_apply,mul_zero]
      exact (Weighted.const (w:=w) 0).weaken (Nat.zero_le _)
    exact (hf.mul jh.2).weaken (by omega)

theorem Weighted.vanish (hf : Weighted w n f) (ht : triangular w T) :
    ((diffOp T)^[n+1]) f = 0 := by
  induction n generalizing f with
  | zero => exact (hf.reduction ht).1 rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hf.reduction ht).2

theorem triangular.nilpotent (ht : triangular w T) : killed T (fun i ↦ w i+1) :=
  fun i ↦ (Weighted.coord (w:=w) i).vanish ht

#print axioms Weighted.on_path
#print axioms triangular.coordinate
#print axioms triangular.poly
#print axioms Weighted.subst
#print axioms triangular.comp
#print axioms Weighted.reduction
#print axioms Weighted.vanish
#print axioms triangular.nilpotent
end Helmholtz.Concentration.MetricPair
end
