import Helmholtz.P1S5Rows

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Substitution into genuine one-dimensional real Taylor jets.
All identities are at order J, with no smoothness beyond J.
-/
noncomputable section
namespace Helmholtz.P1S5Taylor
open Polynomial Helmholtz.Concentration
open scoped ContDiff
set_option maxHeartbeats 1550000

def follow (J : ℕ) (a : ℕ → ℂ) (t : ℝ) (f : ℝ → ℂ) :=
  curve J a (fun l => iteratedDeriv l f t)

variable {J : ℕ} {a : ℕ → ℂ} {t : ℝ} {f g : ℝ → ℂ}

theorem follow_const (J : ℕ) (a : ℕ → ℂ) (t : ℝ) (c : ℂ) :
    follow J a t (fun _ => c) = C c := by
  rw [follow,curve,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp
  intro l _ hl
  simp [iteratedDeriv_const,hl]

theorem follow_mul (hf : ContDiffAt ℝ J f t) (hg : ContDiffAt ℝ J g t) (a : ℕ → ℂ) :
    Same J (follow J a t (f*g)) (follow J a t f * follow J a t g) := by
  let u := fun l => iteratedDeriv l f t
  let v := fun l => iteratedDeriv l g t
  simp only [follow,← evaluate_single]
  refine Same.trans (evaluate_congr a ?_)
    (evaluate_product J a (single u) (single v))
  intro i l hi
  rw [multiply_single,single]
  by_cases he : i=0
  · subst i
    simp only [single,if_true]
    exact iteratedDeriv_mul (hf.of_le (by exact_mod_cast (show l ≤ J by omega) : (l:ℕ∞ω) ≤ J))
      (hg.of_le (by exact_mod_cast (show l ≤ J by omega)))
  simp [he,single]

theorem follow_pow (hf : ContDiffAt ℝ J f t) (a : ℕ → ℂ) (k : ℕ) :
    Same J (follow J a t (f^k)) ((follow J a t f)^k) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    change Same J (follow J a t (fun _ => 1)) 1
    rw [follow_const,map_one]
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (follow_mul (hf.pow k) hf a).trans (ih.mul (.refl _))

theorem follow_sub (hf : ContDiffAt ℝ J f t) (hg : ContDiffAt ℝ J g t) (a : ℕ → ℂ) :
    follow J a t (f-g) = follow J a t f - follow J a t g := by
  unfold follow curve
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  dsimp only
  rw [iteratedDeriv_sub (n:=i) (hf.of_le (by exact_mod_cast hi')) (hg.of_le (by exact_mod_cast hi')),
    sub_div,map_sub,sub_mul]

theorem follow_scale (J : ℕ) (a : ℕ → ℂ) (t : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    follow J a t (fun u => c*f u) = C c * follow J a t f := by
  unfold follow curve
  simp only [iteratedDeriv_const_mul_field,mul_div_assoc,map_mul,mul_assoc,← Finset.mul_sum]

theorem follow_sum {ι : Type*} {S : Finset ι} {F : ι → ℝ → ℂ}
    (hf : ∀ i ∈ S, ContDiffAt ℝ J (F i) t) (a : ℕ → ℂ) :
    follow J a t (fun u => ∑ i ∈ S, F i u) = ∑ i ∈ S, follow J a t (F i) := by
  unfold follow curve
  rw [Finset.sum_comm (s:=S)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  dsimp only
  rw [iteratedDeriv_fun_sum (n:=i) (fun b hb => (hf b hb).of_le (by exact_mod_cast hi')),
    Finset.sum_div,map_sum,Finset.sum_mul]

#print axioms follow_const
#print axioms follow_mul
#print axioms follow_pow
#print axioms follow_sub
#print axioms follow_scale
#print axioms follow_sum
end Helmholtz.P1S5Taylor
end
