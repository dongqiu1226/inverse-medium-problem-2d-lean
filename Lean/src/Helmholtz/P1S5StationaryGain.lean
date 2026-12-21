import Helmholtz.P1TravelPair

/-!
Class C. Lemma 5.9, source/main.tex 3197–3218.
The angular argument controls complex critical values before the
passage to real distance coefficients. Keep the two extra powers
of h from undoing the normalization in the stationary equation.
-/
noncomputable section
namespace Helmholtz.P1JetBound
open Helmholtz.Concentration Helmholtz.P1Flow
set_option maxHeartbeats 1400000

variable {W : Type*} {J : ℕ} {F : Frame W} {Φ Ψ : W → PhaseJet} {L : W → ℝ}

def AngleRoot (J : ℕ) (Φ : PhaseJet) (z z' : Plane) (t : ℝ) (a : ℕ → ℂ) :=
  ∀ i ≤ J, substituted Φ J z z' t a 1 i = 0

theorem choose_angles (hl : ∀ w, F.L w = (L w : ℂ))
    (hΦ : Leading F Φ L) (J : ℕ) : ∃ a, Stationary F J Φ a := by
  have hsol (w : W) : ∃ a, AngleRoot J (Φ w) (F.z w) (F.z' w) (F.θ w) a := by
    have he := leading_derivatives (L w) (F.θ w)
    change iteratedDeriv 1 (lead (L w) (F.θ w)) (F.θ w) = 0 ∧
      iteratedDeriv 2 (lead (L w) (F.θ w)) (F.θ w) = -(L w : ℂ) at he
    rw [← hΦ w,← hl w] at he
    apply solve_stationarity
      (fun j a => substituted (Φ w) J (F.z w) (F.z' w) (F.θ w) a 1 j)
      (F.L w) (F.inv w) J
    · intro a
      simpa [substituted] using he.1
    exact fun _ hj hj' => stationarity_step _ _ _ _ _ he.2 hj hj'
  choose a ha using hsol
  refine ⟨a,fun w => ⟨?_,ha w⟩⟩
  rw [D,hΦ w,hl w]
  exact (leading_derivatives _ _).2

theorem angle_gain {α : ℝ} (ha : 0 ≤ α)
    (hH : ∀ w, ‖F.H w‖ ≤ 1) (hl : ∀ w, F.L w = (L w : ℂ))
    (hL : ∀ w, 1/2 ≤ L w ∧ L w ≤ 1)
    (hΦ : Leading F Φ L) (hΨ : Leading F Ψ L)
    (hAng : AngularEstimates F J Φ Ψ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ w,
      ∀ a b, AngleRoot J (Φ w) (F.z w) (F.z' w) (F.θ w) a →
        AngleRoot J (Ψ w) (F.z w) (F.z' w) (F.θ w) b → ∀ j ≤ J,
      ‖substituted (Φ w) J (F.z w) (F.z' w) (F.θ w) a 0 j -
        substituted (Ψ w) J (F.z w) (F.z' w) (F.θ w) b 0 j‖ ≤
        C * ‖F.H w‖^((J:ℝ)+4) := by
  let ε := fun w => ‖F.H w‖^((J:ℝ)+2)
  have hε : ∀ w, 0 ≤ ε w := fun w => by unfold ε; positivity
  have hi : Paired ε (fun w => (F.L w)⁻¹) (fun w => (F.L w)⁻¹) := by
    refine ⟨2,by norm_num,fun w => ?_⟩
    have h : 0 < L w := lt_of_lt_of_le (by norm_num) (hL w).1
    have hu : ‖(F.L w)⁻¹‖ ≤ 2 := by
      rw [norm_inv,hl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,
        inv_eq_one_div,div_le_iff₀ h]
      linarith [(hL w).1]
    exact ⟨hu,hu,by rw [sub_self,norm_zero]; exact mul_nonneg (by norm_num) (hε w)⟩
  have hder : ∀ i ≤ J, ∀ k ≤ J+1, 0 < i ∨ 0 < k →
      Paired ε (normalized F Φ i k) (normalized F Ψ i k) := by
    intro i hij k hkj hk
    by_cases hz : i = 0
    · subst i
      exact leading_paired hε (fun w => abs_le.mpr
        ⟨by linarith [(hL w).1],(hL w).2⟩) hH hΦ hΨ k (by omega)
    obtain ⟨C,hC,h⟩ := hAng i (by omega) hij k hkj
    exact positive_paired hC ha hε hH h
  obtain ⟨a,hs⟩ := choose_angles hl hΦ J
  obtain ⟨b,ht⟩ := choose_angles hl hΨ J
  obtain ⟨C,hC,h⟩ := critical_gap hε hi hder hs ht (fun w => by rw [D,D,hΦ w,hΨ w])
  refine ⟨C,hC,fun w u v hu hv j hj => ?_⟩
  have he := h w j hj
  have ha' := critical_unique (Φ:=Φ w) (z:=F.z w) (z':=F.z' w) (θ:=F.θ w)
    (F.inv w) (hs w).1 hu (hs w).2 j
  have hb' := critical_unique (Φ:=Ψ w) (z:=F.z w) (z':=F.z' w) (θ:=F.θ w)
    (F.inv w) (ht w).1 hv (ht w).2 j
  rw [ha',hb']
  refine he.trans_eq ?_
  have hpos := norm_pos_iff.mpr (F.ne w)
  rw [show (J:ℝ)+4=(J:ℝ)+2+(2:ℕ) by push_cast; ring,
    Real.rpow_add hpos,Real.rpow_natCast,← mul_assoc]

#print axioms choose_angles
#print axioms angle_gain
end Helmholtz.P1JetBound
end
