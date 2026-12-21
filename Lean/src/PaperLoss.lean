import Mathlib

/- Section 6, lines 2538–2540. Each summand records one differentiated
   product. Repeated seminorms have distinct factor indices. -/
noncomputable section
namespace Helmholtz.Instability.WeylLoss
variable {ι κ : Type*}

theorem product_bound (t : Finset κ) (v c : κ → ℝ) (d : κ → ℕ)
    {N : ℝ} (hN : 1 ≤ N) (hc : ∀ j, 0 ≤ c j)
    (hv : ∀ j, |v j| ≤ c j * N ^ d j) :
    (∏ j ∈ t, |v j|) ≤ (∏ j ∈ t, c j) * N ^ (∑ j ∈ t, d j) := by
  classical
  have hn := zero_le_one.trans hN
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h, Finset.sum_insert h, pow_add]
    exact (mul_le_mul (hv j) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (mul_nonneg (hc j) (pow_nonneg hn _))).trans_eq (by ring)

/-- The exponent is computed before the frequency window, even for
   an empty expansion. No upper bound on N or relation to h is used. -/
theorem remainder_bound (s : Finset ι) (t : ι → Finset κ)
    (c : ι → κ → ℝ) (d : ι → κ → ℕ) (r : ℕ)
    (hc : ∀ i j, 0 ≤ c i j) :
    ∃ L : ℕ, ∀ N h : ℝ, 1 ≤ N → 0 ≤ h →
      ∀ v : ι → κ → ℝ, (∀ i j, |v i j| ≤ c i j * N ^ d i j) →
      h^r * (∑ i ∈ s, ∏ j ∈ t i, |v i j|) ≤
        h^r * (∑ i ∈ s, ∏ j ∈ t i, c i j) * N^L := by
  let D := fun i => ∑ j ∈ t i, d i j
  refine ⟨s.sup D, ?_⟩
  intro N h hN hh v hv
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh _)
  refine Finset.sum_le_sum fun i hi => ?_
  exact (product_bound (t i) (v i) (c i) (d i) hN (hc i) (hv i)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (Finset.le_sup (f := D) hi))
      (Finset.prod_nonneg fun j _ => hc i j))
end Helmholtz.Instability.WeylLoss
end
