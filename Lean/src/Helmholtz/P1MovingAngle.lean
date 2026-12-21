import Helmholtz.P1Envelope

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
The differentiability of the moving formal angle follows from the
coefficient equations. No smooth dependence theorem for a complex
critical point is needed.
-/
noncomputable section
namespace Helmholtz.P1Flow
open Polynomial Helmholtz.Concentration
set_option maxHeartbeats 1100000

variable {J : ℕ} {Φ : ℝ → PhaseJet} {z z' : Plane} {θ : ℝ}
variable {a : ℝ → ℕ → ℂ} {V : ℝ → ℕ → ℂ[X]} {L : ℂ}

theorem stationary_path
    (hL : L ≠ 0) (h₀ : ∀ s, table (Φ s) z z' θ 0 1 = 0)
    (h₂ : ∀ s, table (Φ s) z z' θ 0 2 = -L) (J : ℕ) :
    ∃ a : ℝ → ℕ → ℂ, ∀ s, ∀ i ≤ J,
      substituted (Φ s) J z z' θ (a s) 1 i = 0 := by
  have hp (s : ℝ) : ∃ a : ℕ → ℂ, ∀ i ≤ J,
      substituted (Φ s) J z z' θ a 1 i = 0 := by
    apply solve_stationarity (fun i a => substituted (Φ s) J z z' θ a 1 i) L hL J
    · intro b
      simpa [substituted,table] using h₀ s
    exact fun j hj hj' => stationarity_step (Φ s) z z' θ L (h₂ s) hj hj'
  choose a ha using hp
  exact ⟨a,ha⟩

theorem moving_angle
    (hL : L ≠ 0) (h₂ : ∀ s, table (Φ s) z z' θ 0 2 = -L)
    (hu : ∀ s, ∀ n ≤ J+1, JetDeriv (fun t => taylor J (table (Φ t) z z' θ) n) (V s n) s)
    (hs : ∀ s, ∀ i ≤ J, substituted (Φ s) J z z' θ (a s) 1 i = 0)
    (s : ℝ) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ J) :
    DifferentiableAt ℝ (fun t => a t j) s := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let c := fun t i => if i < j then a t i else 0
    have dc (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ J) :
        HasDerivAt (fun t => c t i) (deriv (fun t => c t i) s) s := by
      apply DifferentiableAt.hasDerivAt
      by_cases h : i < j
      · simpa only [c,if_pos h] using ih i h hi (h.le.trans hj')
      simp [c,h]
    let U := fun t => taylor J (table (Φ t) z z' θ)
    let A := fun t => correction J (c t)
    let W := fun n => V s (n+1) * ((n:ℂ[X])+1)
    have hw (n : ℕ) (hn : n ≤ J) : JetDeriv (fun t => shift (U t) n) (W n) s := by
      simpa only [shift,U,W,mul_zero,add_zero] using
        (hu s (n+1) (by omega)).mul (JetDeriv.const ((n:ℂ[X])+1) s)
    have ha := JetDeriv.correction dc
    have hdiff : DifferentiableAt ℝ
        (fun t => (compose J (shift (U t)) (A t)).coeff j) s := by
      exact ((JetDeriv.sum (S := Finset.range (J+1)) (fun n hn =>
        (hw n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))).mul (ha.pow n))) j).differentiableAt
    have he (t : ℝ) : (compose J (shift (U t)) (A t)).coeff j / L = a t j := by
      have h := stationarity_step (Φ t) z z' θ L (h₂ t) hj hj' (a t) (c t)
        (fun i hi => by simp [c,hi])
      rw [hs t j hj',sub_zero,show c t j = 0 by simp [c],zero_sub,neg_mul_neg] at h
      rw [show U t = taylor J (table (Φ t) z z' θ) by rfl,taylor_shift,
        show A t = correction J (c t) by rfl,substituted_eq hj' hj' _ _ _ _ _ 1,h,
        mul_div_cancel_left₀ _ hL]
    simpa only [he] using hdiff.div_const L

#print axioms stationary_path
#print axioms moving_angle
end Helmholtz.P1Flow
end
