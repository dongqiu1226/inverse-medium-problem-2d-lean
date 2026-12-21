import Helmholtz.P1S4RealRow

/-! Lemma 4.2, lines 895–898, C. Exact order h^(-2-j) for
the jth derivative of a two-sided cutoff kernel. -/
noncomputable section
open ContinuousLinearMap Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Sandwich
open scoped ContDiff
namespace Helmholtz.P1S4Embed

theorem product_bound {h C D : ℝ} (hh : 0 < h) (hC : 0 < C) {j i : ℕ} (hi : i ≤ j)
    {r s : ℝ} (hs : 0 ≤ s) (hr : r ≤ C*(h^(i+1))⁻¹)
    (ht : s ≤ D*(h^(j-i+1))⁻¹) :
    (j.choose i:ℝ)*r*s ≤ (j.choose i:ℝ)*(C*D*(h^(j+2))⁻¹) := by
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) ht hs (by positivity)).trans_eq ?_
  rw [show j+2=i+1+(j-i+1) by omega,pow_add]
  ring

theorem derivative_bound {u v : Plane → State}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (A : Op) {h C D : ℝ} (hh : 0 < h) (hC : 0 < C) (j : ℕ)
    (h₁ : ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i u x‖ ≤ C*(h^(i+1))⁻¹)
    (h₂ : ∀ i ≤ j, ∀ y, ‖iteratedFDeriv ℝ i v y‖ ≤ D*(h^(i+1))⁻¹)
    (p : Pair) :
    ‖iteratedFDeriv ℝ j (kernel A u v) p‖ ≤ ‖A‖ * (comb j * (C*D*(h^(j+2))⁻¹)) := by
  have hf : ContDiff ℝ ∞ (rowFst u) := dual.contDiff.comp (hu.comp (fst ℝ Plane Plane).contDiff)
  have hg : ContDiff ℝ ∞ (colSnd v) := hv.comp (snd ℝ Plane Plane).contDiff
  refine ((pairing A).norm_iteratedFDeriv_le_of_bilinear hf hg p (n:=j)
    (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).trans ?_
  apply mul_le_mul (pairing_bound A) _ (by positivity) (norm_nonneg _)
  rw [comb,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact product_bound hh hC hi' (norm_nonneg _)
    ((first_bound hu i p).trans (h₁ i hi' _))
    ((second_bound hv (j-i) p).trans (h₂ (j-i) (Nat.sub_le _ _) _))

#print axioms product_bound
#print axioms derivative_bound
end Helmholtz.P1S4Embed
end
