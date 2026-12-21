import Helmholtz.P1Stationary

/-!
Class C. Lemma 5.9, source/main.tex 3202–3218.
Verify the normalization hypotheses directly from angular estimates.
-/
noncomputable section
namespace Helmholtz.P1JetBound
open Helmholtz.Concentration
set_option maxHeartbeats 800000
variable {W : Type*} {ε : W → ℝ} {J : ℕ} {F : Frame W}
variable {Φ Ψ : W → PhaseJet}

def lead (L θ u : ℝ) := ((L * Real.cos (u - θ) : ℝ) : ℂ)

theorem lead_second (L θ : ℝ) : deriv (deriv (lead L θ)) = -(lead L θ) := by
  have h : deriv (lead L θ) = fun u => (((-L)*Real.sin (u-θ) : ℝ) : ℂ) := by
    funext u
    change deriv (fun t : ℝ => ((L * Real.cos (t-θ) : ℝ) : ℂ)) u = _
    simpa [lead] using (((hasDerivAt_id u).sub_const θ).cos.const_mul L).ofReal_comp.deriv
  rw [h]
  funext u
  simpa [lead] using (((hasDerivAt_id u).sub_const θ).sin.const_mul (-L)).ofReal_comp.deriv

theorem lead_bound (L θ : ℝ) : ∀ k : ℕ, ‖iteratedDeriv k (lead L θ) θ‖ ≤ |L|
  | 0 => by simp [lead]
  | 1 => by rw [show iteratedDeriv 1 (lead L θ) θ = 0 from (leading_derivatives L θ).1]
            simp
  | n+2 => by
    rw [iteratedDeriv_succ',iteratedDeriv_succ',lead_second,iteratedDeriv_neg,norm_neg]
    exact lead_bound L θ n

def Leading (F : Frame W) (Φ : W → PhaseJet) (L : W → ℝ) :=
  ∀ w, (fun u => Φ w 0 (F.z' w) u - Φ w 0 (F.z w) u) = lead (L w) (F.θ w)

theorem leading_paired {L : W → ℝ} (he : ∀ w, 0 ≤ ε w)
    (hL : ∀ w, |L w| ≤ 1) (hH : ∀ w, ‖F.H w‖ ≤ 1)
    (hΦ : Leading F Φ L) (hΨ : Leading F Ψ L) (k : ℕ) (hk : 1 ≤ k) :
    Paired ε (normalized F Φ 0 k) (normalized F Ψ 0 k) := by
  refine ⟨1,zero_le_one,fun w => ?_⟩
  simp only [normalized,D,hΦ w,hΨ w,sub_self,norm_zero,one_mul]
  refine ⟨?_,?_,he w⟩ <;>
    first
    | have hp := norm_pos_iff.mpr (F.ne w)
      by_cases ha : k = 1
      · rw [ha,show iteratedDeriv 1 (lead (L w) (F.θ w)) (F.θ w) = 0 from
          (leading_derivatives (L w) (F.θ w)).1]
        simp
      rw [norm_div,norm_mul,norm_pow,norm_pow,div_le_iff₀ (by positivity),one_mul]
      exact (mul_le_of_le_one_left (by positivity) ((lead_bound _ _ k).trans (hL w))).trans
        (pow_le_pow_of_le_one hp.le (hH w) (by omega))

/-- Positive phase orders retain a factor h^(i a), at most one.
This version permits different constants for each derivative. -/
theorem positive_paired {C α : ℝ} {i k : ℕ} (hC : 0 ≤ C) (ha : 0 ≤ α)
    (he : ∀ w, 0 ≤ ε w) (hH : ∀ w, ‖F.H w‖ ≤ 1)
    (hd : ∀ w, let B := C * ‖F.H w‖ ^ ((i:ℝ)*α+2-k);
        ‖D F Φ i k w‖ ≤ B ∧ ‖D F Ψ i k w‖ ≤ B ∧
        ‖D F Φ i k w - D F Ψ i k w‖ ≤ B * ε w) :
    Paired ε (normalized F Φ i k) (normalized F Ψ i k) := by
  refine ⟨C,hC,fun w => ?_⟩
  have hp := norm_pos_iff.mpr (F.ne w)
  have hpow : C * ‖F.H w‖ ^ ((i:ℝ)*α+2-k) * ‖F.H w‖^k ≤ C * ‖F.H w‖^2 := by
    rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add hp,sub_add_cancel,
      Real.rpow_add hp,Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one hp.le (hH w) (by positivity))) hC
  obtain ⟨h₁,h₂,h₃⟩ := hd w
  simp only [normalized,← sub_div,← sub_mul,norm_div,norm_mul,norm_pow,div_le_iff₀ (by positivity : 0 < ‖F.H w‖^2)]
  refine ⟨(mul_le_mul_of_nonneg_right h₁ (by positivity)).trans hpow,
    (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans hpow,?_⟩
  refine (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans ?_
  rw [mul_right_comm,mul_right_comm C (ε w)]
  exact mul_le_mul_of_nonneg_right hpow (he w)

#print axioms lead_second
#print axioms lead_bound
#print axioms leading_paired
#print axioms positive_paired
end Helmholtz.P1JetBound
end
