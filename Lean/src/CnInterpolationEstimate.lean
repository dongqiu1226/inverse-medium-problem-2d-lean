import CnScaleChoice

/-!
Proposition 3.3. The sampled data term and the approximation remainder
are estimated separately. All exponential constants are fixed before the
function f, frequency cell K, order N and data are chosen.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
namespace Helmholtz.Direct.Interpolation


open Helmholtz.Direct.Comparison (penalty penalty_ge penalty_nn)

def totalRate (α D : ℝ) (t : ℕ) := nodeRate α+D*expandRate t

variable {α D c K E Y H : ℝ} {N t : ℕ}

theorem loss_control (hα : α < 1) (hK : 0 < K) (hD : 0 ≤ D)
    (ht : 1 ≤ t) (N : ℕ) :
    Real.exp (nodeRate α*N)*Real.exp (D*penalty K (t*N)) ≤
      Real.exp (totalRate α D t*penalty K N) := by
  rw [← Real.exp_add,Real.exp_le_exp,totalRate]
  linarith only [mul_le_mul_of_nonneg_left (penalty_ge hK N) (nodeRate_pos hα).le,
    mul_le_mul_of_nonneg_left (penalty_expand hK ht N) hD]

theorem residual_control (h : nodeRate α+1 ≤ c*(t:ℝ)) (N : ℕ) :
    Real.exp (nodeRate α*N)*Real.exp (-c*((t*N:ℕ):ℝ)) ≤ Real.exp (-(N:ℝ)) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) N)]

theorem node_spend (hα : α < 1) (hK : 0 < K) (hN : 1 ≤ N)
    (hD : 0 ≤ D) (ht : 1 ≤ t) (ht' : nodeRate α+1 ≤ c*(t:ℝ))
    (he : 0 ≤ E) (hy : 0 ≤ Y) :
    2*sampleCost α N *
      (Real.exp (D*penalty K (t*N))*(2*((N:ℝ)+1)*E) +
       Real.exp (-c*((t*N:ℕ):ℝ))*Y) ≤
      Real.exp (totalRate α D t*penalty K N)*E + Real.exp (-(N:ℝ))*Y := by
  have hh := node_budget hα hN
  have hp := sampleCost_pos hα N
  rw [mul_add]
  apply add_le_add
  · have hi := mul_le_mul_of_nonneg_right hh
      (show 0 ≤ Real.exp (D*penalty K (t*N))*E by positivity)
    have hj := mul_le_mul_of_nonneg_right (loss_control hα hK hD ht N) he
    linarith only [hi,hj]
  · have hl : 2*sampleCost α N ≤ Real.exp (nodeRate α*N) :=
      (le_mul_of_one_le_right (by positivity) (show 1 ≤ 2*((N:ℝ)+1) by linarith [Nat.cast_nonneg (α := ℝ) N])).trans hh
    have hi := mul_le_mul_of_nonneg_right hl
      (show 0 ≤ Real.exp (-c*((t*N:ℕ):ℝ))*Y by positivity)
    have hj := mul_le_mul_of_nonneg_right (residual_control ht' N) hy
    linarith only [hi,hj]

theorem threshold_order {C : ℝ} (hK : 0 < K) (hN : graphThreshold C*K ≤ (N:ℝ)) :
    1 ≤ N := by
  have ht : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) (threshold_radius hK hN)
  exact (show 0 < N by exact_mod_cast ht)

theorem interpolation_control (hd : RootDivision) (hm : DiskMaximum)
    (hα₀ : 0 < α) (hα : α < 1) (hK : 0 < K) (hD : 0 ≤ D)
    (ht : 1 ≤ t) (ht' : nodeRate α+1 ≤ c*(t:ℝ))
    (hH : 0 ≤ H) (hY : 0 ≤ Y) {C : ℝ}
    (hN : graphThreshold C*K ≤ (N:ℝ)) {e : ℝ → ℝ} (he : ∀ x, 0 ≤ e x)
    (hi : IntegrableOn e (Icc (α*K) K)) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hc : ∀ z : ℂ, ‖z‖ = (N:ℝ) → ‖f z‖ ≤ H*Real.exp (C*N)*Y)
    (hb : ∀ k ∈ Icc (α*K) K, ‖f (k:ℂ)‖ ≤ H*
      (Real.exp (D*penalty K (t*N))*e k + Real.exp (-c*((t*N:ℕ):ℝ))*Y)) :
    ‖f 0‖ ≤ H*(Real.exp (totalRate α D t*penalty K N)*mean e α K +
      2*Real.exp (-(N:ℝ))*Y) := by
  obtain ⟨X,hX,hs,hg⟩ := nodes hα hK he hi N
  have hx (i : ℕ) (hi : i ≤ N) : |X i| ≤ K := by
    rw [abs_of_nonneg ((mul_pos hα₀ hK).le.trans (hX i hi).1)]
    exact (hX i hi).2
  have hn := threshold_order hK hN
  have hr : 2*K ≤ (N:ℝ) := by linarith [threshold_radius hK hN]
  have he₀ := mean_nonneg hα hK he
  let M := H*(Real.exp (D*penalty K (t*N))*(2*((N:ℝ)+1)*mean e α K) +
    Real.exp (-c*((t*N:ℕ):ℝ))*Y)
  have hM : 0 ≤ M := by unfold M; positivity
  have h₁ (j : ℕ) (hj : j ≤ N) : ‖f (X j:ℂ)‖ ≤ M :=
    (hb _ (hX j hj)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hs j hj) (Real.exp_pos _).le) le_rfl) hH)
  have h₂ := stable_interpolation hd hm hα hK hr hn hg hx hf hM h₁ hc
  have h₃ := mul_le_mul_of_nonneg_left (node_spend hα hK hn hD ht ht' he₀ hY) hH
  have h₄ := mul_le_mul_of_nonneg_left (factor_power hK hN) (mul_nonneg hH hY)
  unfold M at h₂
  linarith only [h₂,h₃,h₄]

#print axioms loss_control
#print axioms residual_control
#print axioms node_spend
#print axioms threshold_order
#print axioms interpolation_control

end Helmholtz.Direct.Interpolation
end
