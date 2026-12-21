import Helmholtz.P1Cosine

/-!
Class C. Lemma 5.9, source/main.tex 3192–3218.
From the endpoint jets in the large-angle region, deduce the gain in
the actual distance Taylor coefficients. The hypotheses about
stationarity and the critical value are precisely the two identities
in the first conclusion of Lemma B.2.
-/
noncomputable section
namespace Helmholtz.P1JetBound
open Helmholtz.Concentration
set_option maxHeartbeats 1100000
variable {W : Type*} {J : ℕ} {F : Frame W}
variable {Φ Ψ : W → PhaseJet} {L : W → ℝ} {d e : W → ℝ → ℝ}

def Fits (F : Frame W) (J : ℕ) (Φ : W → PhaseJet) (d : W → ℝ → ℝ) :=
  ∀ w, ∃ a, (∀ j ≤ J, substituted (Φ w) J (F.z w) (F.z' w) (F.θ w) a 1 j = 0) ∧
    ∀ j ≤ J, substituted (Φ w) J (F.z w) (F.z' w) (F.θ w) a 0 j =
      (distanceCoeff (d w) j : ℂ)

theorem fits_stationary (hl : ∀ w, F.L w = (L w : ℂ))
    (hΦ : Leading F Φ L) (hd : Fits F J Φ d) :
    ∃ a, Stationary F J Φ a ∧ ∀ w, ∀ j ≤ J,
      substituted (Φ w) J (F.z w) (F.z' w) (F.θ w) (a w) 0 j =
        (distanceCoeff (d w) j : ℂ) := by
  choose a ha hb using hd
  refine ⟨a,fun w => ⟨?_,ha w⟩,hb⟩
  rw [D,hΦ w,hl w]
  exact (leading_derivatives (L w) (F.θ w)).2

def AngularEstimates (F : Frame W) (J : ℕ) (Φ Ψ : W → PhaseJet) (α : ℝ) :=
  ∀ i, 1 ≤ i → i ≤ J → ∀ k ≤ J+1, ∃ C : ℝ, 0 ≤ C ∧
    ∀ w, let B := C * ‖F.H w‖ ^ ((i:ℝ)*α+2-k);
      ‖D F Φ i k w‖ ≤ B ∧ ‖D F Ψ i k w‖ ≤ B ∧
      ‖D F Φ i k w - D F Ψ i k w‖ ≤ B * ‖F.H w‖^((J:ℝ)+2)

theorem distance_coefficients {α : ℝ} (ha : 0 ≤ α)
    (hH : ∀ w, ‖F.H w‖ ≤ 1) (hl : ∀ w, F.L w = (L w : ℂ))
    (hL : ∀ w, 1/2 ≤ L w ∧ L w ≤ 1)
    (hΦ : Leading F Φ L) (hΨ : Leading F Ψ L)
    (hd : Fits F J Φ d) (he : Fits F J Ψ e) (hAng : AngularEstimates F J Φ Ψ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ w, ∀ j ≤ J,
      |distanceCoeff (d w) j - distanceCoeff (e w) j| ≤ C * ‖F.H w‖^((J:ℝ)+2) := by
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
  obtain ⟨a,hs,hA⟩ := fits_stationary hl hΦ hd
  obtain ⟨b,ht,hB⟩ := fits_stationary hl hΨ he
  obtain ⟨C,hC,h⟩ := critical_gap hε hi hder hs ht (fun w => by rw [D,D,hΦ w,hΨ w])
  refine ⟨C,hC,fun w j hj => ?_⟩
  have hv := h w j hj
  rw [hA w j hj,hB w j hj,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hv
  exact hv.trans (mul_le_of_le_one_right (mul_nonneg hC.le (hε w))
    (pow_le_one₀ (norm_nonneg _) (hH w)))

#print axioms fits_stationary
#print axioms distance_coefficients
end Helmholtz.P1JetBound
end
