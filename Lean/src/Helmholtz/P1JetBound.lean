import Helmholtz.Concentration

/-!
Class C, source/main.tex 3202–3218.
Uniform, parameter-dependent stability of a finite critical-value series.
This file treats the coefficient calculus. In particular all constants
are chosen before the parameter w (a chord and a small scale) is given.
-/
noncomputable section
namespace Helmholtz.P1JetBound
open Helmholtz.Concentration Polynomial
set_option maxHeartbeats 700000
variable {W : Type*} {ε : W → ℝ} {f g f' g' : W → ℂ}

/-- Both functions are bounded, and their difference has order ε. -/
def Paired (ε : W → ℝ) (f g : W → ℂ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖f w‖ ≤ C ∧ ‖g w‖ ≤ C ∧ ‖f w - g w‖ ≤ C * ε w

theorem Paired.congr (p : Paired ε f g) (hf : ∀ w, f w = f' w) (hg : ∀ w, g w = g' w) :
    Paired ε f' g' := by rwa [← funext hf,← funext hg]

theorem Paired.const (he : ∀ w, 0 ≤ ε w) (z : ℂ) :
    Paired ε (fun _ => z) (fun _ => z) := by
  refine ⟨‖z‖,norm_nonneg _,fun w => ⟨le_rfl,le_rfl,?_⟩⟩
  simpa using mul_nonneg (norm_nonneg z) (he w)

theorem Paired.add (p : Paired ε f g) (q : Paired ε f' g') :
    Paired ε (fun w => f w + f' w) (fun w => g w + g' w) := by
  obtain ⟨A,ha,h⟩ := p
  obtain ⟨B,hb,k⟩ := q
  refine ⟨A+B,by positivity,fun w => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h w
  obtain ⟨k₁,k₂,k₃⟩ := k w
  refine ⟨(norm_add_le _ _).trans (add_le_add h₁ k₁),
    (norm_add_le _ _).trans (add_le_add h₂ k₂),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h₃ k₃)

theorem Paired.mul (p : Paired ε f g) (q : Paired ε f' g') :
    Paired ε (fun w => f w * f' w) (fun w => g w * g' w) := by
  obtain ⟨A,ha,h⟩ := p
  obtain ⟨B,hb,k⟩ := q
  have ht : A*B ≤ 2*A*B := by nlinarith
  refine ⟨2*A*B,by positivity,fun w => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h w
  obtain ⟨k₁,k₂,k₃⟩ := k w
  rw [norm_mul,norm_mul]
  refine ⟨(mul_le_mul h₁ k₁ (norm_nonneg _) ha).trans ht,
    (mul_le_mul h₂ k₂ (norm_nonneg _) ha).trans ht,?_⟩
  rw [show f w * f' w - g w * g' w = f w * (f' w - g' w) + (f w - g w) * g' w by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul h₁ k₃ (norm_nonneg _) ha)
    ((mul_le_mul_of_nonneg_left k₂ (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right h₃ hb))).trans ?_
  exact le_of_eq (by ring)

theorem Paired.sum (he : ∀ w, 0 ≤ ε w) {ι : Type*} {s : Finset ι}
    {a b : ι → W → ℂ} (h : ∀ i ∈ s, Paired ε (a i) (b i)) :
    Paired ε (fun w => ∑ i ∈ s, a i w) (fun w => ∑ i ∈ s, b i w) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Paired.const he 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {a b : W → ℕ → ℂ} {J : ℕ}

/-- Polynomial multiplication is reduced to an antidiagonal sum.
Only coefficients of strictly positive order up to k are used. -/
theorem Paired.power (he : ∀ w, 0 ≤ ε w) (n k : ℕ) (hk : k ≤ J)
    (h : ∀ i, 1 ≤ i → i ≤ k → Paired ε (fun w => a w i) (fun w => b w i)) :
    Paired ε (fun w => ((correction J (a w))^n).coeff k)
      (fun w => ((correction J (b w))^n).coeff k) := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero]
    exact Paired.const he _
  | succ n ih =>
    simp only [pow_succ,Polynomial.coeff_mul]
    apply Paired.sum he
    rintro ⟨r,s⟩ hrs
    have heq : r + s = k := by simpa using hrs
    apply Paired.mul
    · exact ih r (by omega) (fun i hi hi' => h i hi (by omega))
    by_cases hs : s = 0
    · simp only [hs,correction_zero]
      exact Paired.const he 0
    simp only [correction_coeff (J := J) (j := s) _ (by omega) (by omega)]
    exact h s (by omega) (by omega)

#print axioms Paired.congr
#print axioms Paired.const
#print axioms Paired.add
#print axioms Paired.mul
#print axioms Paired.sum
#print axioms Paired.power
end Helmholtz.P1JetBound
end
