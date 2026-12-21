import CnTurnLength

/-!
Appendix A, lines 2752–2755. Bisect accumulated variation. Each leaf is a graph over its initial direction and the depth only depends on the initial radius and the first-order metric bounds.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


variable {a b H : ℝ} {F v : ℝ → ℝ} {d : ℝ → Plane}

def lengthMap (d : ℝ → Plane) := prim (fun s ↦ ‖deriv d s‖)

theorem cut_add (hc : Continuous v) (hm : Monotone v) (hF : Continuous F)
    (hb : ∀ x y : ℝ, x ≤ y → v y-v x ≤ 1/2 → (∫ t in x..y, F t) ≤ H)
    (k : ℕ) (hab : a ≤ b) (hv : v b-v a ≤ (2:ℝ)^k/2) :
    (∫ t in a..b, F t) ≤ 2^k*H := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero] at hv
    simpa using hb _ _ hab hv
  | succ k ih =>
    have hv₀ := hm hab
    obtain ⟨c,hd,he⟩ := intermediate_value_Icc hab hc.continuousOn
      (show (v a+v b)/2 ∈ Icc (v a) (v b) from ⟨by linarith,by linarith⟩)
    rw [pow_succ] at hv
    have h₁ := ih hd.1 (by linarith)
    have h₂ := ih hd.2 (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable a c) (hF.intervalIntegrable c b),pow_succ]
    linarith only [h₁,h₂]

theorem length_mono (hd : ContDiff ℝ ∞ d) : Monotone (lengthMap d) := by
  intro x y hxy
  apply sub_nonneg.mp
  rw [lengthMap,← integral_prim (hd.continuous_deriv (by simp)).norm]
  exact intervalIntegral.integral_nonneg_of_forall hxy fun _ ↦ norm_nonneg _

theorem limited_turn (hd : ContDiff ℝ ∞ d) (hab : a ≤ b)
    (hb : lengthMap d b-lengthMap d a ≤ 1/2) (s : ℝ) (hs : s ∈ Icc a b) :
    ‖d s-d a‖ ≤ 1/2 := by
  have h₁ := hd.continuous_deriv (by simp)
  have h₂ := length_mono hd hs.2
  have h₃ : lengthMap d s-lengthMap d a ≤ 1/2 := by linarith
  rw [lengthMap,← integral_prim h₁.norm] at h₃
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ (hd.differentiable (by simp) u).hasDerivAt)
    (h₁.intervalIntegrable (μ := volume) a s)
  rw [← he,intervalIntegral.integral_of_le hs.1]
  rw [intervalIntegral.integral_of_le hs.1] at h₃
  exact (norm_integral_le_integral_norm _).trans h₃

theorem axis_angle (hd : ContDiff ℝ ∞ d) (hu : ∀ s, ‖d s‖ = 1) (hab : a ≤ b)
    (hb : lengthMap d b-lengthMap d a ≤ 1/2) (s : ℝ) (hs : s ∈ Icc a b) :
    1/2 ≤ inner ℝ (d a) (d s) := by
  have h₀ := limited_turn hd hab hb s hs
  have h₁ := (le_abs_self _).trans (abs_real_inner_le_norm (d s-d a) (d s))
  rw [inner_sub_left,real_inner_self_eq_norm_sq,hu] at h₁
  linarith

#print axioms cut_add
#print axioms length_mono
#print axioms limited_turn
#print axioms axis_angle

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
