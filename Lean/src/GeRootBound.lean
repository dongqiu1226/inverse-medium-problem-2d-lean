import GeEnergyBound

/-!
Appendix B.2, line 3000. Classification C.
Differentiate the square identity. The two undifferentiated factors
produce the denominator 2d. This is the first estimate requiring
separated endpoints.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def rootCost (c D : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => rootCost c D j + (D + (j:ℝ) * (rootCost c D j)^2)/c

variable {c D s : ℝ} {d : ℝ → ℝ} {N k : ℕ}

theorem rootCost_pos (hc : 0 < c) (hD : 0 ≤ D) (k : ℕ) :
    0 < rootCost c D k := by
  induction k with
  | zero => simp [rootCost]
  | succ j ih =>
    rw [rootCost]
    positivity

theorem square_coefficient (hd : NearC N d s) (hk : k+1 ≤ N) :
    rc (fun u ↦ d u * d u) s (k+1) =
      2*d s*rc d s (k+1) +
        ∑ i ∈ Finset.range k, rc d s (i+1)*rc d s (k-i) := by
  rw [hd.rc_mul hd hk,Finset.sum_range_succ _ (k+1),Finset.sum_range_succ']
  simp only [Nat.sub_self,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,rc_zero]
  ring

theorem distance_step (hd : NearC N d s)
    (hsq : Cap N 1 s N D (fun u ↦ d u * d u)) (hc : 0 < c)
    (hl : c ≤ 2*d s) (hk : k+1 ≤ N) {B : ℝ} (hb : ∀ j ≤ k, |rc d s j| ≤ B) :
    |rc d s (k+1)| ≤ (D + (k:ℝ)*B^2)/c := by
  let R (i : ℕ) := rc d s (i+1) * rc d s (k-i)
  have hR : |∑ i ∈ Finset.range k, R i| ≤ (k:ℝ)*B^2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range k, B^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have h₁ := Finset.mem_range.mp hi
        have hu := hb (i+1) (by omega)
        have hv := hb (k-i) (by omega)
        unfold R
        rw [abs_mul,pow_two]
        exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
      _ = _ := by simp
  have hg : |rc (fun u ↦ d u*d u) s (k+1)| ≤ D := by
    simpa [weight] using hsq.2.2 _ hk
  have hd₁ : 2*d s*rc d s (k+1) =
      rc (fun u ↦ d u*d u) s (k+1) - ∑ i ∈ Finset.range k, R i := by
    rw [square_coefficient hd hk]
    exact (add_sub_cancel_right _ _).symm
  rw [le_div_iff₀ hc,mul_comm]
  calc
    _ ≤ (2*d s)*|rc d s (k+1)| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    _ = |2*d s*rc d s (k+1)| := by rw [abs_mul,abs_of_pos (hc.trans_le hl)]
    _ ≤ _ := by
      rw [hd₁]
      exact (abs_sub _ _).trans (add_le_add hg hR)

theorem root_bound (hd : NearC N d s)
    (hsq : Cap N 1 s N D (fun u ↦ d u * d u))
    (hc : 0 < c) (hl : c ≤ 2*d s) (hu : d s ≤ 1) (hk : k ≤ N) :
    ∀ j ≤ k, |rc d s j| ≤ rootCost c D k := by
  induction k with
  | zero =>
    intro j hj
    have h : j = 0 := by omega
    rw [h,rc_zero,abs_of_nonneg (by linarith : 0 ≤ d s),rootCost]
    exact hu
  | succ k ih =>
    have hi := ih (by omega)
    have hD := hsq.2.1
    intro j hj
    rw [rootCost]
    rcases eq_or_lt_of_le hj with h|h
    · subst j
      exact (distance_step hd hsq hc hl hk hi).trans
        (le_add_of_nonneg_left (rootCost_pos hc hD k).le)
    · exact (hi j (by omega)).trans (le_add_of_nonneg_right (by positivity))

#print axioms rootCost_pos
#print axioms square_coefficient
#print axioms distance_step
#print axioms root_bound
end Helmholtz.Concentration.BTwo.Ge
end
