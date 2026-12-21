import Helmholtz.P1MovingAngle

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Uniqueness of the critical value through order J and the common-flow
comparison. The endpoints can come from arbitrary solutions of the
stationarity equations, as in Lemma B.2.
-/
noncomputable section
namespace Helmholtz.P1Flow
open Polynomial Helmholtz.Concentration
set_option maxHeartbeats 900000

variable {J : ℕ} {Φ : PhaseJet} {z z' : Plane} {θ : ℝ} {L : ℂ}

theorem stationary_unique {a b : ℕ → ℂ}
    (hL : L ≠ 0) (h₂ : table Φ z z' θ 0 2 = -L)
    (ha : ∀ i ≤ J, substituted Φ J z z' θ a 1 i = 0)
    (hb : ∀ i ≤ J, substituted Φ J z z' θ b 1 i = 0) :
    correction J a = correction J b := by
  let c : ℕ → ℂ := fun i => if i = 0 then a 0 else b i
  have hc : correction J c = correction J b := by simp [correction,c]
  have he : ∀ j ≤ J, a j = c j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases hz : j = 0
      · simp [c,hz]
      have h₁ : substituted Φ J z z' θ c 1 j = 0 := by
        unfold substituted
        rw [hc]
        exact hb j hj
      have h := stationarity_step Φ z z' θ L h₂ (by omega : 1 ≤ j) hj
        a c (fun i hi => ih i hi (hi.le.trans hj))
      rw [ha j hj,h₁,sub_zero] at h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr hL))).symm
  rw [← hc]
  unfold correction
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [he (i+1) (Finset.mem_range.mp hi)]

theorem critical_unique {a b : ℕ → ℂ}
    (hL : L ≠ 0) (h₂ : table Φ z z' θ 0 2 = -L)
    (ha : ∀ i ≤ J, substituted Φ J z z' θ a 1 i = 0)
    (hb : ∀ i ≤ J, substituted Φ J z z' θ b 1 i = 0) (j : ℕ) :
    substituted Φ J z z' θ a 0 j = substituted Φ J z z' θ b 0 j := by
  unfold substituted
  rw [stationary_unique hL h₂ ha hb]

/-- The coefficient form of the differentiated phase equation evaluated
at an arbitrary formal angle. P is the left momentum and G the finite
generator jet there. The right momentum is P plus the angular derivative
of the phase difference. -/
def CommonFlow (J : ℕ) (U : ℝ → PhaseJet) (z z' : Plane) (θ : ℝ) :=
  ∃ (L : ℂ) (V : ℝ → ℕ → ℂ[X])
    (P : ℝ → (ℕ → ℂ) → Fin (J+1) → ℂ)
    (G : ℝ → (ℕ → ℂ) → (Fin (J+1) → ℂ) → ℕ → ℂ),
    L ≠ 0 ∧ (∀ s, table (U s) z z' θ 0 1 = 0) ∧
    (∀ s, table (U s) z z' θ 0 2 = -L) ∧
    (∀ s, ∀ n ≤ J+1, JetDeriv (fun t => taylor J (table (U t) z z' θ) n) (V s n) s) ∧
    ∀ s, ∀ a : ℕ → ℂ, ∀ j ≤ J, (compose (J+1) (V s) (correction J a)).coeff j =
      G s a (fun i => P s a i + substituted (U s) J z z' θ a 1 i.val) j - G s a (P s a) j

theorem flow_values {U : ℝ → PhaseJet} {a b : ℕ → ℂ}
    (hu : CommonFlow J U z z' θ)
    (ha : ∀ i ≤ J, substituted (U 1) J z z' θ a 1 i = 0)
    (hb : ∀ i ≤ J, substituted (U 0) J z z' θ b 1 i = 0) :
    ∀ j ≤ J, substituted (U 1) J z z' θ a 0 j = substituted (U 0) J z z' θ b 0 j := by
  obtain ⟨L,V,P,G,hL,h₀,h₂,hv,hg⟩ := hu
  obtain ⟨c,hc⟩ := stationary_path hL h₀ h₂ J
  have hp := critical_constant (b := fun s i => deriv (fun t => c t i) s)
    (fun s => P s (c s)) (fun s => G s (c s))
    (fun s i hi hi' => (moving_angle hL h₂ hv hc s i hi hi').hasDerivAt)
    hv hc (fun s => hg s (c s))
  intro j hj
  rw [critical_unique hL (h₂ 1) ha (hc 1),hp j hj,critical_unique hL (h₂ 0) (hc 0) hb]

#print axioms stationary_unique
#print axioms critical_unique
#print axioms flow_values
end Helmholtz.P1Flow
end
