import CnDyadic

/-!
Appendix A. Polynomial prefactors disappear through one dyadic induction. Only the first moment uses the exponential-in-time comparison.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

variable {A r T Q Y b : ℝ}

theorem iterative_bound {I : ℕ → ℝ → ℝ} (hA : 1 ≤ A) (hr : 1 ≤ r)
    (hT : T ≤ A) (ht : 0 ≤ T)
    (hc : ∀ n, 1 ≤ n → ContinuousOn (I n) (Icc 0 T))
    (hn : ∀ n, 1 ≤ n → ∀ s ∈ Icc 0 T, 0 ≤ I n s)
    (h₀ : ∀ n, 1 ≤ n → I n 0 ≤ A)
    (hd : ∀ n, 1 ≤ n → ∀ s ∈ Ioo 0 T, ∃ v D : ℝ,
      HasDerivAt (I n) v s ∧ 0 ≤ D ∧ v+D ≤ reaction A r n*(1+I n s) ∧
        I (2*n) s ≤ I n s*(1+I n s+D)) (j : ℕ) :
    moment T (I (2^j)) ≤ (ceiling A r)^(2^j) := by
  let X := fun n ↦ moment T (I n)
  apply dyadic (X := X) (overhead_ge hA hr) _ _ _ j
  · intro n hp
    exact zero_le_one.trans (moment_one (hc n hp) ht (hn n hp))
  · apply first_scaled hA hr hT ht (hc 1 le_rfl) (h₀ 1 le_rfl)
    intro s hs
    obtain ⟨v,D,hv,hD,he,_⟩ := hd 1 le_rfl s hs
    exact ⟨v,hv,by linarith⟩
  · intro n hp
    apply (moment_double hA (reaction_ge hA hr hp) hT ht
      (hc n hp) (hc (2*n) (by omega)) (hn n hp) (h₀ n hp) (hd n hp)).trans_eq
    unfold overhead budget reaction X
    ring

theorem no_dyadic_gap (hQ : 0 < Q) (hb : 0 < b)
    (h : ∀ j : ℕ, b*Y^(2^j:ℕ) ≤ Q^(2^j:ℕ)) : Y ≤ Q := by
  by_contra! hh
  have h₁ : 1 < Y/Q := (one_lt_div hQ).mpr hh
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/b) h₁
  have h₂ : j ≤ 2^j := j.lt_two_pow_self.le
  have h₃ := hj.trans_le (pow_le_pow_right₀ h₁.le h₂)
  rw [div_pow,div_lt_div_iff₀ hb (pow_pos hQ _),one_mul] at h₃
  linarith only [h j,h₃]

#print axioms iterative_bound
#print axioms no_dyadic_gap

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
