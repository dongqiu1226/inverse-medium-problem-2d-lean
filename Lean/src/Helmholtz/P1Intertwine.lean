import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Section 6, lines 2365–2388, C. The finite off-axis conjugation
on the actual coefficient fields. All commutator errors are retained.
L j is the coefficient of order j+1, while B i has order i. -/
noncomputable section
open Finset
namespace Helmholtz.Instability.P1Off

theorem triangle {V : Type*} [AddCommMonoid V] (n : ℕ) (f : ℕ → ℕ → V) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1-i), f i j) =
      ∑ k ∈ range (n+1), ∑ i ∈ range (k+1), f i (k-i) := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1+a.2,a.1⟩) (fun a _ => ⟨a.2,a.1-a.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_range] at *
    omega
  · rintro ⟨k,i⟩ h
    simp only [mem_sigma,mem_range] at *
    omega
  · rintro ⟨i,j⟩ _
    simp
  · rintro ⟨k,i⟩ h
    simp only [mem_sigma,mem_range] at h
    simp [Nat.add_sub_of_le (show i ≤ k by omega)]
  · rintro ⟨i,j⟩ _
    simp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (P : X →ₗ[ℝ] X) (Q : X →L[ℝ] X) (B L : ℕ → X →ₗ[ℝ] X) (v : ℕ → X)

def field (n : ℕ) : X := ∑ i ∈ range (n+1), B i (v (n-i))

def defect (k : ℕ) (x : X) :=
  P (B (k+1) x) - B (k+1) (P x) - Q (B k x) +
    ∑ i ∈ range (k+1), B i (L (k-i) x)

/-- Collect the two finite convolution sums before taking norms. -/
theorem cancel (n : ℕ) (h₀ : ∀ x, B 0 x = x)
    (he : ∀ j ≤ n, P (v (j+1)) = ∑ i ∈ range (j+1), L i (v (j-i))) :
    P (field B v (n+1)) - Q (field B v n) =
      (∑ k ∈ range (n+1), defect P Q B L k (v (n-k))) + B (n+1) (P (v 0)) := by
  have hpair : (∑ i ∈ range (n+1+1), B i (P (v (n+1-i)))) =
      (∑ k ∈ range (n+1), ∑ i ∈ range (k+1), B i (L (k-i) (v (n-k)))) + B (n+1) (P (v 0)) := by
    rw [sum_range_succ, Nat.sub_self,add_left_inj]
    let f := fun i j => B i (L j (v (n-i-j)))
    refine Eq.trans ?_ ((triangle n f).trans ?_)
    · apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [show n+1-i=n-i+1 by omega,he (n-i) (by omega),map_sum]
    · refine sum_congr rfl fun k hk => sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      unfold f
      rw [show n-i-(k-i)=n-k by omega]
  unfold field defect
  rw [map_sum,map_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    add_assoc _ _ (B (n+1) (P (v 0))),← hpair]
  rw [sum_range_succ',sum_range_succ' (f := fun i => B i (P (v (n+1-i)))) (n := n+1)]
  simp only [Nat.sub_zero,h₀,Nat.add_sub_add_right]
  abel

theorem error_bound (n : ℕ) (h₀ : ∀ x, B 0 x = x)
    (he : ∀ j ≤ n, P (v (j+1)) = ∑ i ∈ range (j+1), L i (v (j-i)))
    {η ε : ℝ} (hcut : ‖B (n+1) (P (v 0))‖ ≤ η)
    (herror : ∀ i ≤ n, ‖defect P Q B L i (v (n-i))‖ ≤ ε) :
    ‖P (field B v (n+1)) - Q (field B v n)‖ ≤ ((n:ℝ)+1)*ε + η := by
  rw [cancel P Q B L v n h₀ he]
  refine (norm_add_le _ _).trans (add_le_add ?_ hcut)
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i hi =>
    herror i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans_eq ?_)
  simp [nsmul_eq_mul]

#print axioms triangle
#print axioms cancel
#print axioms error_bound
end Helmholtz.Instability.P1Off
