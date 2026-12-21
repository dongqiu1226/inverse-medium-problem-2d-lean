import CnSmoothJet

/-!
Appendix A, lines 2802–2810. Choose one smoothing scale for the entire flow. The r^6 approximation exponent dominates the r^4 curvature loss, uniformly up to extinction.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


variable {C ρ d A B η J r : ℝ} {N : ℕ}

theorem sixth_dominates (D K : ℝ) (hK : 0 < K) :
    ∃ r : ℝ, 1 ≤ r ∧ K*Real.exp (D*r^4)*Trace.rate (r^3) ≤ 1 := by
  let r := max 1 (D+K)
  have hr : 1 ≤ r := le_max_left _ _
  have hd : K ≤ r^2-D := by nlinarith [show D+K ≤ r from le_max_right _ _]
  have h₁ := (le_mul_of_one_le_right hK.le (show 1 ≤ r^4 from one_le_pow₀ hr)).trans
    (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ r^4))
  have h₂ : K ≤ Real.exp ((r^3)^2-D*r^4) := by
    linarith only [h₁,Real.add_one_le_exp ((r^3)^2-D*r^4)]
  refine ⟨r,hr,?_⟩
  rw [Trace.rate,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  rwa [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h₂

theorem choose_scale (hC : 0 < C) (hρ : 0 < ρ) (hd : 0 < d)
    (hA : 0 < A) (hη : 0 < η) (hJ : 0 < J) (N : ℕ) :
    ∃ r : ℝ, 1 ≤ r ∧ A*Trace.rate (r^3) ≤ 1 ∧ J*(A*Trace.rate (r^3)) ≤ η ∧
      slopeBudget C ρ d A r N*(A*Trace.rate (r^3)) ≤ 1/C := by
  let V := anchorScale C ρ d
  let B := stripBudget C ρ d A N
  let K := A + J*A/η + C*Real.sqrt C*V*A
  have hV : 0 < V := hρ.trans_le (anchor_ge hC hρ hd)
  have hj : 0 < J*A/η := by positivity
  have hs : 0 < C*Real.sqrt C*V*A := by positivity
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨r,hr,he⟩ := sixth_dominates (exponent B) K hK
  change K*ceiling B r*Trace.rate (r^3) ≤ 1 at he
  have hx := rate_pos (r^3)
  have hq := (zero_lt_one.trans_le (ceiling_ge B r))
  have h₀ := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hK.le (ceiling_ge B r)) hx.le).trans he
  refine ⟨r,hr,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (show A ≤ K by unfold K; linarith) hx.le).trans h₀
  · have h₁ := (mul_le_mul_of_nonneg_right
      (show J*A/η ≤ K by unfold K; linarith) hx.le).trans h₀
    rw [div_mul_eq_mul_div,div_le_iff₀ hη,one_mul] at h₁
    rwa [← mul_assoc]
  · have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show C*Real.sqrt C*V*A ≤ K by unfold K; linarith) hq.le) hx.le).trans he
    rw [le_div_iff₀ hC,slopeBudget,margin,one_div,div_inv_eq_mul]
    change Real.sqrt C*(V*ceiling B r)*(A*Trace.rate (r^3))*C ≤ 1
    linarith only [h₁]

theorem close_mono {m n : Fn} (h : C1Close m n B) (he : B ≤ η) : C1Close m n η :=
  fun x ↦ ⟨(h x).1.trans he,(h x).2.trans he⟩

#print axioms sixth_dominates
#print axioms choose_scale
#print axioms close_mono

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
