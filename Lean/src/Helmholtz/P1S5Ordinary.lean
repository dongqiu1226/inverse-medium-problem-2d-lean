import Mathlib

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
A centered Taylor polynomial with complex coefficients in a real
variable realizes precisely the prescribed derivatives.
-/
noncomputable section
namespace Helmholtz.P1S5Partial
set_option maxHeartbeats 1350000

def ordinary (N : ℕ) (u : ℕ → ℂ) (p x : ℝ) :=
  ∑ i ∈ Finset.range (N+1), ((i.factorial:ℂ)⁻¹) * (u i * ((x:ℂ)-p)^i)

theorem ordinary_at (N : ℕ) (u : ℕ → ℂ) (p : ℝ) :
    ordinary N u p p = u 0 := by
  rw [ordinary,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp
  intro i _ hi
  simp [zero_pow hi]

theorem normalized_term (i : ℕ) (u : ℂ) (p x : ℝ) :
    HasDerivAt (fun y : ℝ => ((((i+1).factorial:ℂ)⁻¹) * (u*((y:ℂ)-p)^(i+1))))
      (((i.factorial:ℂ)⁻¹) * (u*((x:ℂ)-p)^i)) x := by
  have hd := ((((hasDerivAt_id' x).ofReal_comp.sub_const (p:ℂ)).pow (i+1)).const_mul u
    |>.const_mul (((i+1).factorial:ℂ)⁻¹))
  refine hd.congr_deriv ?_
  have hn : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have hf : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.succ_sub_one,Complex.ofReal_one]
  field_simp

theorem ordinary_deriv (N : ℕ) (u : ℕ → ℂ) (p : ℝ) :
    deriv (ordinary (N+1) u p) = ordinary N (fun i => u (i+1)) p := by
  funext x
  have he : ordinary (N+1) u p =
      fun y : ℝ => (∑ i ∈ Finset.range (N+1), (((i+1).factorial:ℂ)⁻¹) *
        (u (i+1) * ((y:ℂ)-p)^(i+1))) + u 0 := by
    funext y
    rw [ordinary,Finset.sum_range_succ']
    simp
  rw [he]
  exact ((HasDerivAt.fun_sum (u:=Finset.range (N+1))
    (fun i _ => normalized_term i (u (i+1)) p x)).add_const (u 0)).deriv

theorem ordinary_jet {N k : ℕ} (hk : k ≤ N) (u : ℕ → ℂ) (p : ℝ) :
    iteratedDeriv k (ordinary N u p) p = u k := by
  induction k generalizing N u with
  | zero => rw [iteratedDeriv_zero,ordinary_at]
  | succ k ih =>
    cases N with
    | zero => omega
    | succ N => rw [iteratedDeriv_succ',ordinary_deriv,ih (by omega)]

#print axioms ordinary_at
#print axioms normalized_term
#print axioms ordinary_deriv
#print axioms ordinary_jet
end Helmholtz.P1S5Partial
end
