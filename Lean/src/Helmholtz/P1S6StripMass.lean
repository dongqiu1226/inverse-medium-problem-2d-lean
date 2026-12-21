import Helmholtz.P1S6Local

/-! Section 6. Ordinary pointwise bounds suffice on the physical segment. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def OnStrip (ψ χ : ℝ → ℂ) (w : ℝ × ℝ → ℂ) (C : ℝ) :=
  ∀ x ∈ tsupport ψ, ∀ t ∈ Icc (0:ℝ) π, ∀ y ∈ tsupport χ, ‖w (x+t,y)‖ ≤ C

def depth (χ : ℝ → ℂ) (n : ℕ) := ∑ l ∈ Finset.range (n+1), mass (jet χ l)

def cost (ψ χ : ℝ → ℂ) (n : ℕ) := budget ψ n * depth χ (n+1)

variable {ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {n j l : ℕ} {C D X t : ℝ}

theorem depth_nonneg (χ : ℝ → ℂ) (n : ℕ) : 0 ≤ depth χ n :=
  Finset.sum_nonneg (fun _ _ => mass_nonneg _)

theorem cost_nonneg (ψ χ : ℝ → ℂ) (n : ℕ) : 0 ≤ cost ψ χ n :=
  mul_nonneg (budget_nonneg _ _) (depth_nonneg _ _)

theorem depth_le (χ : ℝ → ℂ) (hl : l ≤ n) : mass (jet χ l) ≤ depth χ n :=
  Finset.single_le_sum (f:=fun i => mass (jet χ i))
    (fun _ _ => mass_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))

theorem Patch.strip_mass (hw : Patch w) (hψ : Test ψ) (hχ : Test χ) (ξ : ℝ)
    (hs : OnStrip ψ χ w C) (ht : t ∈ Icc (0:ℝ) π)
    (hj : j ≤ n) (hl : l ≤ n+1) :
    mass (row ξ (jet ψ j) (mask (jet χ l) (travel t w))) ≤ cost ψ χ n * C^2 := by
  have hh := (hw.travel_patch t).masked (hχ.jet_test l)
  have hf := hh.row_test ξ (hψ.jet_test j)
  have hi := (hχ.jet_test l).sq_integrable
  have hu : mass (row ξ (jet ψ j) (mask (jet χ l) (travel t w))) ≤
      (size (jet ψ j))^2 * C^2 * mass (jet χ l) := by
    unfold mass
    rw [← integral_const_mul]
    refine integral_mono hf.sq_integrable (hi.const_mul _) (fun y => ?_)
    have hb : ∀ x ∈ tsupport (jet ψ j),
        ‖mask (jet χ l) (travel t w) (x,y)‖ ≤ C * ‖jet χ l y‖ := by
      intro x hx
      rw [mask,travel,norm_mul,mul_comm]
      by_cases hy : jet χ l y = 0
      · simp [hy]
      exact mul_le_mul_of_nonneg_right (hs x (jet_support ψ j hx) t ht y
        (jet_support χ l (subset_tsupport _ hy))) (norm_nonneg _)
    have he := pow_le_pow_left₀ (norm_nonneg _) (slice_bound ξ (hψ.jet_test j) hb) 2
    rw [mul_pow,mul_pow] at he
    exact he.trans_eq (by ring)
  apply hu.trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (budget_le ψ hj) (depth_le χ hl)
    (mass_nonneg _) (budget_nonneg _ _)) (sq_nonneg _)

#print axioms depth_nonneg
#print axioms cost_nonneg
#print axioms depth_le
#print axioms Patch.strip_mass
end Helmholtz.Instability.P1Strip
