import Helmholtz.P1S6ModalStep

/-! Section 6. Summed guided-mode estimate. Mode normalizations cancel exactly. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {f ψ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {q ξ B : ℝ} {m j : ℕ}

theorem mass_nonneg (f : ℝ → ℂ) : 0 ≤ mass f :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem Test.sum_le (hf : Test f) (hm : (m:ℝ) ≤ q) :
    ∑ j ∈ Finset.range m, portion f (mode q j) ≤ mass f :=
  (le_add_of_nonneg_left (tail_nonneg _ _ _)).trans (hf.parseval hm).ge

theorem Test.moment_bound (hf : Test f) (hm : (m:ℝ) ≤ q) (hj : j < m)
    (hb : mass f ≤ B) :
    ‖moment f (mode q j)‖ ≤ Real.sqrt (B * pair (mode q j) (mode q j)) := by
  have hlt : (j:ℝ) < m := by exact_mod_cast hj
  have hp := mode_pos (hlt.trans_le hm)
  have hh : portion f (mode q j) ≤ B :=
    (Finset.single_le_sum (f:=fun i => portion f (mode q i))
      (fun _ _ => portion_nonneg _ _) (Finset.mem_range.mpr hj)).trans
      ((hf.sum_le hm).trans hb)
  exact Real.le_sqrt_of_sq_le ((div_le_iff₀ hp).mp hh)

theorem Patch.portion_step (hw : Patch w) (hψ : Test ψ) (hξ : 0 ≤ ξ)
    (hm : (m:ℝ) ≤ q) (hj : j < m) (hB : 0 ≤ B)
    (hs : ∀ t ∈ Icc (0:ℝ) π, mass (row ξ ψ (travel t (helm q w))) ≤ B) :
    ξ^2 * portion (row ξ ψ (delta q w)) (mode q j) ≤ 2*π^2*B +
      2 * portion (row ξ (deriv ψ) (delta q w)) (mode q j) := by
  have hlt : (j:ℝ) < m := by exact_mod_cast hj
  have hp := mode_pos (hlt.trans_le hm)
  have hh := hw.mode_step_bound hψ hξ (hlt.trans_le hm) (fun t ht =>
    (((hw.helm_test q).travel_patch t).row_test ξ hψ).moment_bound hm hj (hs t ht))
  let a := Real.sqrt (B * pair (mode q j) (mode q j))
  let b := ‖moment (row ξ (deriv ψ) (delta q w)) (mode q j)‖
  have hc : a^2 = B * pair (mode q j) (mode q j) :=
    Real.sq_sqrt (mul_nonneg hB hp.le)
  have hu := pow_le_pow_left₀ (mul_nonneg hξ (norm_nonneg _)) hh 2
  have hd : (a*π+b)^2 ≤ 2*π^2*(B*pair (mode q j) (mode q j)) + 2*b^2 := by
    rw [← hc]
    nlinarith [sq_nonneg (a*π-b)]
  have ht := hu.trans hd
  rw [mul_pow] at ht
  unfold portion
  field_simp
  unfold b at ht
  linarith

#print axioms mass_nonneg
#print axioms Test.sum_le
#print axioms Test.moment_bound
#print axioms Patch.portion_step
end Helmholtz.Instability.P1Strip
