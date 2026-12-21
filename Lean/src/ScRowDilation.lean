import ScSliceMoment

/-!
The two-dimensional phase integral after translation and
dilation. The h² Jacobian is retained before cancelling the
normalization of the kernel.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {a : Phase → ℂ}

theorem row_decay (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x z, ‖inverseIntegral (symbolRow a x) z‖ ≤ C*radialTail ‖z‖ := by
  obtain ⟨A,ha',ha₀⟩ := uniform_moment 0 ha hk
  obtain ⟨B,hb,hb₃⟩ := uniform_moment 3 ha hk
  refine ⟨8*(A+B),by positivity,?_⟩
  intro x z
  unfold radialTail
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rcases le_total ‖z‖ 1 with h | h
  · have h₀ := ha₀ x z
    rw [pow_zero,one_mul] at h₀
    have h₁ : (1+‖z‖)^3 ≤ (2:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    exact (mul_le_mul h₀ h₁ (by positivity) ha'.le).trans (by linarith)
  have h₁ : (1+‖z‖)^3 ≤ (2*‖z‖)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow] at h₁
  exact (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans (by nlinarith only [hb₃ x z,ha'])

theorem row_integral (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x,
      Integrable (fun z ↦ ‖inverseIntegral (symbolRow a x) z‖) ∧
      (∫ z, ‖inverseIntegral (symbolRow a x) z‖) ≤ C := by
  obtain ⟨D,hD,hd⟩ := row_decay ha hk
  obtain ⟨W,hW,hw⟩ := plane_tail
  refine ⟨D*W,by positivity,?_⟩
  intro x
  obtain ⟨hi,hb⟩ := hw 0
  have he (z : Plane) : ‖inverseIntegral (symbolRow a x) z‖ ≤ D*radialTail (dist 0 z) :=
    by simpa only [dist_zero_left] using hd x z
  have hs : AEStronglyMeasurable (fun z => ‖inverseIntegral (symbolRow a x) z‖) volume := (inverse_continuous (row_symbol_smooth ha x).continuous
    (row_symbol_compact hk x)).norm.aestronglyMeasurable
  have hj := (hi.const_mul D).mono_nonneg hs
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall he)
  refine ⟨hj,(integral_mono hj (hi.const_mul D) he).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb hD.le

theorem row_dilation {s : ℝ} (hp : 0 < s) (x : Plane) (f : Plane → ℝ) :
    (∫ y, f (s⁻¹ • (x-y))) = s^2 * ∫ y, f y := by
  rw [← integral_add_right_eq_self (fun y ↦ f (s⁻¹ • (x-y))) x]
  simp only [show ∀ y : Plane, x-(y+x) = -y by intro y; abel]
  rw [integral_neg_eq_self (fun y : Plane ↦ f (s⁻¹ • y))]
  have hd := Measure.integral_comp_smul (volume : Measure Plane) f s⁻¹
  simpa [Plane,smul_eq_mul,abs_of_pos hp,abs_of_pos (inv_pos.mpr hp),
    abs_of_nonneg (sq_nonneg s),inv_pow] using hd

theorem row_joint (ha : Continuous a) (hk : HasCompactSupport a) :
    Continuous (fun z : Phase ↦ inverseIntegral (symbolRow a z.1) z.2) := by
  obtain ⟨b,hb,h⟩ := symbol_envelope ha hk
  rw [continuous_iff_continuousAt]
  intro z
  unfold ContinuousAt inverseIntegral
  refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_
  · refine Eventually.of_forall fun u ↦ ?_
    exact ((phase_cont _).mul (ha.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · refine Eventually.of_forall fun u ↦ Eventually.of_forall fun p ↦ ?_
    rw [norm_mul,phase_norm,one_mul]
    exact h _ _
  refine Eventually.of_forall fun p ↦ ?_
  have hc : Continuous (fun u : Phase ↦ posPhase u.2 p * symbolRow a u.1 p) := by
    unfold posPhase symbolRow
    fun_prop
  exact hc.continuousAt

#print axioms row_decay
#print axioms row_integral
#print axioms row_dilation
#print axioms row_joint

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
