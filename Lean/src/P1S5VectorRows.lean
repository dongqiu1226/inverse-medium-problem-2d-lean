import Helmholtz.P1S5Rows
import CoAngularFlow

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Connect the concrete triangular vector field with the angular
substitution in the envelope argument. The right-hand side has
the leading λ and the Taylor factorials of the generator.
-/
noncomputable section
namespace Helmholtz.P1S5Taylor
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Polynomial
set_option maxHeartbeats 1450000

def values (x : AngularJet) : Rows := fun n r => x (n,r)
def velocity (x : AngularJet) : Rows := raise (fun n r => x (n,r+1))
def expansion (A : GeneratorData) (x : AngularJet) (k : ℕ) : Rows :=
  fun n r => ((k.factorial:ℂ)⁻¹) * multiply (single (A k)) (jetPower x k) n r
def flux (J : ℕ) (a : ℕ → ℂ) (A : GeneratorData) (P : ℂ[X]) :=
  ∑ k ∈ Finset.range (J+1),
    C ((k.factorial:ℂ)⁻¹) * curve J a (A k) * P^k

theorem power_rows (x : AngularJet) (k : ℕ) :
    jetPower x (k+1) = multiply (velocity x) (jetPower x k) := by
  funext n r
  rw [jetPower,velocity,multiply_raise]

theorem power_eval (J : ℕ) (a : ℕ → ℂ) (x : AngularJet) (k : ℕ) :
    Same J (evaluate J a (jetPower x k)) ((evaluate J a (velocity x))^k) := by
  induction k with
  | zero =>
    have he : jetPower x 0 = fun n r => if n=0 ∧ r=0 then 1 else 0 := by
      funext n r
      rw [jetPower]
    rw [he,evaluate_unit,map_one,pow_zero]
  | succ k ih =>
    rw [power_rows,pow_succ']
    exact (evaluate_product J a _ _).trans ((Same.refl _).mul ih)

theorem expansion_eval (J : ℕ) (a : ℕ → ℂ) (A : GeneratorData) (x : AngularJet) (k : ℕ) :
    Same J (evaluate J a (expansion A x k))
      (C ((k.factorial:ℂ)⁻¹) * curve J a (A k) * (evaluate J a (velocity x))^k) := by
  unfold expansion
  rw [evaluate_scale,mul_assoc,← evaluate_single]
  exact (Same.refl _).mul ((evaluate_product J a _ _).trans
    ((Same.refl _).mul (power_eval J a x k)))

theorem vector_rows (A : GeneratorData) (x : AngularJet) {n J : ℕ} (hn : n ≤ J) (r : ℕ) :
    values (vectorField A x) n r =
      (∑ k ∈ Finset.range (J+1), expansion A x k) n r := by
  simp only [values,vectorField,Finset.sum_apply,expansion,multiply_single,
    Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ hn)) ?_)
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  intro k _ hk
  apply Finset.sum_eq_zero
  intro l _
  simp only [Finset.mem_range] at hk
  rw [power_vanish x (by omega : n < k),mul_zero,mul_zero]

theorem vector_eval (J : ℕ) (a : ℕ → ℂ) (A : GeneratorData) (x : AngularJet) :
    Same J (evaluate J a (values (vectorField A x))) (flux J a A (evaluate J a (velocity x))) := by
  have he := evaluate_congr (J:=J) (f:=values (vectorField A x))
    (g:=∑ k ∈ Finset.range (J+1), expansion A x k) a
    (fun i r hi => vector_rows A x (by omega) r)
  rw [evaluate_sum] at he
  exact he.trans (Same.sum (fun k _ => expansion_eval J a A x k))

theorem velocity_eval (J : ℕ) (a : ℕ → ℂ) (A : GeneratorData) (x : AngularJet) :
    Same J (evaluate J a (raise (values (vectorField A x))))
      (X * flux J a A (evaluate J a (velocity x))) :=
  (evaluate_raise J a _).trans ((Same.refl _).mul (vector_eval J a A x))

#print axioms power_rows
#print axioms power_eval
#print axioms expansion_eval
#print axioms vector_rows
#print axioms vector_eval
#print axioms velocity_eval
end Helmholtz.P1S5Taylor
end
