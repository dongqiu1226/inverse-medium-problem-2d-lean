import Helmholtz.P1S6Directions

/-! Lemma 6.3, lines 2513–2555. Class C. Ordered exponential coefficients for the Weyl product. Both momentum and position choices are summed before using the form of p. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : Fin 2 → E) {n : ℕ}

def transpose {n : ℕ} (s : Fin n → Bool) (i : Fin n) := !(s i)

def polarity {n : ℕ} (s : Fin n → Bool) : ℝ :=
  ∏ i, if s i then (1:ℝ) else -1

def orderedTerm (a b : Phase E → ℝ) (x : Phase E) (v : Fin n → Fin 2) (s : Fin n → Bool) :=
  polarity s * word (dirs e s v) a x * word (dirs e (transpose s) v) b x

def weyl (n : ℕ) (a b : Phase E → ℝ) (x : Phase E) :=
  (n.factorial:ℝ)⁻¹ * ∑ v : Fin n → Fin 2, ∑ s : Fin n → Bool, orderedTerm e a b x v s

theorem pure_sum (hn : 0 < n) (f : (Fin n → Bool) → ℝ)
    (h : ∀ s, s ≠ (fun _ => true) → s ≠ (fun _ => false) → f s = 0) :
    ∑ s : Fin n → Bool, f s = f (fun _ => true) + f (fun _ => false) := by
  classical
  have hd : (fun _ : Fin n => true) ≠ (fun _ => false) := by
    intro he
    have h' : true = false := congrFun he ⟨0,hn⟩
    contradiction
  let t : Finset (Fin n → Bool) := {fun _ => true,fun _ => false}
  have he : ∑ s ∈ t, f s = ∑ s : Fin n → Bool, f s := by
    apply Finset.sum_subset (Finset.subset_univ t)
    intro s _ hs
    simp only [t,Finset.mem_insert,Finset.mem_singleton,not_or] at hs
    exact h s hs.1 hs.2
  rw [← he]
  exact Finset.sum_pair hd

omit [FiniteDimensional ℝ E] in
theorem true_term (a b : Phase E → ℝ) (x : Phase E) (v : Fin n → Fin 2) :
    orderedTerm e a b x v (fun _ => true) =
      word (frequencyWord e v) a x * word (coordinateWord e v) b x := by
  have he : transpose (n:=n) (fun _ => true) = fun _ => false := rfl
  rw [orderedTerm,he,dirs_true,dirs_false]
  simp [polarity]

omit [FiniteDimensional ℝ E] in
theorem false_term (a b : Phase E → ℝ) (x : Phase E) (v : Fin n → Fin 2) :
    orderedTerm e a b x v (fun _ => false) =
      (-1:ℝ)^n * (word (coordinateWord e v) a x * word (frequencyWord e v) b x) := by
  have he : transpose (n:=n) (fun _ => false) = fun _ => true := rfl
  rw [orderedTerm,he,dirs_true,dirs_false,mul_assoc]
  simp [polarity]

#print axioms transpose
#print axioms polarity
#print axioms orderedTerm
#print axioms weyl
#print axioms pure_sum
#print axioms true_term
#print axioms false_term
end Model
end Helmholtz.Instability.P1Flow

