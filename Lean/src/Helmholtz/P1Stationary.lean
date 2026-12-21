import Helmholtz.P1JetScale

/-!
Class C, source/main.tex 3202–3218.
The already defined angular stationarity equation determines each
coefficient from strictly lower orders. No lower bound on the distance
to the exceptional set, and no real-valuedness of the angular jets, is
used in this argument.
-/
noncomputable section
namespace Helmholtz.P1JetBound
open Helmholtz.Concentration
set_option maxHeartbeats 1000000

variable {W : Type*} {ε : W → ℝ} {J : ℕ} {F : Frame W}
variable {Φ Ψ : W → PhaseJet} {a b : W → ℕ → ℂ}

def Stationary (F : Frame W) (J : ℕ) (Φ : W → PhaseJet) (a : W → ℕ → ℂ) :=
  ∀ w, D F Φ 0 2 w = -F.L w ∧ ∀ j ≤ J,
    substituted (Φ w) J (F.z w) (F.z' w) (F.θ w) (a w) 1 j = 0

def cut (a : W → ℕ → ℂ) (j : ℕ) (w : W) (i : ℕ) := if i < j then a w i else 0

theorem recover (hs : Stationary F J Φ a) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ J) (w : W) :
    value F J Φ (cut a j) 1 j w * (F.L w)⁻¹ = angle F a w j := by
  have h := stationarity_step (Φ w) (F.z w) (F.z' w) (F.θ w) (F.L w)
    (hs w).1 hj hj' (a w) (cut a j w) (fun i hi => by simp [cut,hi])
  rw [(hs w).2 j hj',sub_zero,show cut a j w j = 0 by simp [cut],zero_sub,neg_mul_neg] at h
  rw [value,h,angle]
  have hH := F.ne w
  have hL := F.inv w
  field_simp

theorem stationary_angles (he : ∀ w, 0 ≤ ε w)
    (hl : Paired ε (fun w => (F.L w)⁻¹) (fun w => (F.L w)⁻¹))
    (hd : ∀ i ≤ J, ∀ k ≤ J+1, 0 < i ∨ 0 < k →
      Paired ε (normalized F Φ i k) (normalized F Ψ i k))
    (ha : Stationary F J Φ a) (hb : Stationary F J Ψ b) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ J) :
    Paired ε (fun w => angle F a w j) (fun w => angle F b w j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hp : ∀ i, 1 ≤ i → i ≤ j → Paired ε
        (fun w => angle F (cut a j) w i) (fun w => angle F (cut b j) w i) := by
      intro i hi hi'
      by_cases his : i < j
      · simpa only [angle,cut,if_pos his] using ih i his hi (hi'.trans hj')
      simp only [angle,cut,if_neg his,zero_div]
      exact Paired.const he 0
    exact ((Paired.substitute he hd hj hj' (le_refl 1) hp).mul hl).congr
      (recover ha hj hj') (recover hb hj hj')

theorem stationary_values (he : ∀ w, 0 ≤ ε w)
    (hl : Paired ε (fun w => (F.L w)⁻¹) (fun w => (F.L w)⁻¹))
    (hd : ∀ i ≤ J, ∀ k ≤ J+1, 0 < i ∨ 0 < k →
      Paired ε (normalized F Φ i k) (normalized F Ψ i k))
    (ha : Stationary F J Φ a) (hb : Stationary F J Ψ b) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ J) :
    Paired ε (value F J Φ a 0 j) (value F J Ψ b 0 j) :=
  Paired.substitute he hd hj hj' (Nat.zero_le 1)
    (fun i hi hi' => stationary_angles he hl hd ha hb i hi (hi'.trans hj'))

/-- Uniform estimate for the *original* critical values, including
the common zeroth order term. The h² factor is retained. -/
theorem critical_gap (he : ∀ w, 0 ≤ ε w)
    (hl : Paired ε (fun w => (F.L w)⁻¹) (fun w => (F.L w)⁻¹))
    (hd : ∀ i ≤ J, ∀ k ≤ J+1, 0 < i ∨ 0 < k →
      Paired ε (normalized F Φ i k) (normalized F Ψ i k))
    (ha : Stationary F J Φ a) (hb : Stationary F J Ψ b)
    (h₀ : ∀ w, D F Φ 0 0 w = D F Ψ 0 0 w) :
    ∃ C : ℝ, 0 < C ∧ ∀ w, ∀ j ≤ J,
      ‖substituted (Φ w) J (F.z w) (F.z' w) (F.θ w) (a w) 0 j -
        substituted (Ψ w) J (F.z w) (F.z' w) (F.θ w) (b w) 0 j‖ ≤
        C * ε w * ‖F.H w‖^2 := by
  have hbound (j : ℕ) (hj : j ≤ J) : ∃ C : ℝ, 0 < C ∧ ∀ w,
      ‖value F J Φ a 0 j w - value F J Ψ b 0 j w‖ ≤ C * ε w := by
    by_cases hz : j = 0
    · refine ⟨1,one_pos,fun w => ?_⟩
      have hzero := h₀ w
      simp only [D,iteratedDeriv_zero] at hzero
      simpa [value,hz,substituted,hzero] using he w
    obtain ⟨C,hC,h⟩ := stationary_values he hl hd ha hb j (by omega) hj
    exact ⟨C+1,by positivity,fun w => (h w).2.2.trans
      (mul_le_mul_of_nonneg_right (by linarith) (he w))⟩
  choose C hc hp using hbound
  let A : ℕ → ℝ := fun j => if hj : j ≤ J then C j hj else 0
  have hn (j : ℕ) : 0 ≤ A j := by
    unfold A
    split
    · exact (hc _ _).le
    exact le_rfl
  refine ⟨(∑ j ∈ Finset.range (J+1), A j)+1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => hn j) one_pos,?_⟩
  intro w j hj
  have hc' : C j hj ≤ (∑ l ∈ Finset.range (J+1), A l) + 1 := by
    have hu := Finset.single_le_sum (f := A) (fun i _ => hn i)
      (Finset.mem_range.mpr (show j < J+1 by omega))
    rw [show A j = C j hj by simp [A,hj]] at hu
    exact hu.trans (le_add_of_nonneg_right zero_le_one)
  have ht := (hp j hj w).trans (mul_le_mul_of_nonneg_right hc' (he w))
  simp only [value,pow_zero,mul_one,← sub_div,norm_div,norm_pow] at ht
  have hnH := norm_pos_iff.mpr (F.ne w)
  exact (div_le_iff₀ (by positivity : 0 < ‖F.H w‖^2)).mp ht

#print axioms recover
#print axioms stationary_angles
#print axioms stationary_values
#print axioms critical_gap
end Helmholtz.P1JetBound
end
