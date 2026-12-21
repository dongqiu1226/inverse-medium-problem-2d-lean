import CnNearTrace

/-!
Lemma 2.3, lines 536–545. First send the observation radius to infinity with the mode fixed, then sum in the mode. No asymptotic uniform in Hankel order is assumed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


open Helmholtz.Optimality.AngularParity.Disk (low_hankel)

variable {H : Profile} {k k₀ c : ℝ} {j : ℤ}
variable {v w : Field} {A B : Slice}

theorem far_multiplier (h : Nicholson H) (hk : 0 < k)
    (a : ℂ) (j : ℤ) :
    ∀ᶠ r in atTop, k*‖outgoingScale k r*(H j.natAbs (k*r)*a)‖^2 ≤ 16*‖a‖^2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (4*(j.natAbs:ℝ)/(3*k))] with r hr hj
  have hi : (j.natAbs:ℝ) ≤ 3*(k*r)/4 := by linarith [(div_le_iff₀ (by positivity)).mp hj]
  have hq := low_hankel h (mul_pos hk hr) hi
  have hh := pow_le_pow_left₀ (norm_nonneg _) hq 2
  rw [div_pow,Real.sq_sqrt (mul_pos hk hr).le,le_div_iff₀ (by positivity)] at hh
  rw [norm_mul,norm_mul,scale_norm,mul_pow,mul_pow,Real.sq_sqrt hr.le]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖a‖)]

theorem single_mode (h : Nicholson H) (d : Relations H) (ho : ExteriorModes H)
    (hk : 0 < k) (hc : 0 < c) (hl : c ≤ k*‖H j.natAbs k‖^2)
    (hv : Exterior k 1 v) (hw : Exterior k 1 w)
    (ha : Pattern k v A) (hb : Pattern k w B) :
    ‖raw (A-B) j‖^2 ≤ 16/c * ‖raw (sectionAt v 1-sectionAt w 1) j‖^2 := by
  obtain ⟨p,hp⟩ := closed_modes ho d hk zero_lt_one hv j
  obtain ⟨q,hq⟩ := closed_modes ho d hk zero_lt_one hw j
  have h₀ := (raw_trace_limit ha hv.1.continuous j).sub (raw_trace_limit hb hw.1.continuous j)
  have h₁ := h₀.norm.pow 2
  have h₂ : k*‖raw A j-raw B j‖^2 ≤ 16*‖p-q‖^2 := by
    apply le_of_tendsto (h₁.const_mul k)
    filter_upwards [eventually_ge_atTop (1:ℝ),far_multiplier h hk (p-q) j] with r hr hr'
    rw [hp _ hr,hq _ hr,← mul_sub,← mul_sub]
    exact hr'
  rw [raw_sub (far_cont ha hv.1.continuous) (far_cont hb hw.1.continuous),
    raw_sub (section_cont hv.1.continuous _) (section_cont hw.1.continuous _),
    hp _ le_rfl,hq _ le_rfl,mul_one,← mul_sub,norm_mul,mul_pow]
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  apply le_of_mul_le_mul_left _ hk
  linarith only [mul_le_mul_of_nonneg_right h₂ hc.le,
    mul_le_mul_of_nonneg_right hl (sq_nonneg ‖p-q‖)]

theorem incident_comparison (h : Nicholson H) (d : Relations H) (ho : ExteriorModes H)
    (hP : CircleParseval) (hk₀ : 0 < k₀) (hk : k₀ ≤ k)
    (hv : Exterior k 1 v) (hw : Exterior k 1 w)
    (ha : Pattern k v A) (hb : Pattern k w B) :
    sectionMass (A-B) ≤ (16/lowerRate k₀)*sectionMass (sectionAt v 1-sectionAt w 1) := by
  refine circle_bound hP ((far_cont ha hv.1.continuous).sub (far_cont hb hw.1.continuous))
    ((section_cont hv.1.continuous _).sub (section_cont hw.1.continuous _)) ?_
  intro i
  exact single_mode h d ho (hk₀.trans_le hk) (lowerRate_pos hk₀)
    (lower_rate h hk₀ i.natAbs hk) hv hw ha hb

#print axioms far_multiplier
#print axioms single_mode
#print axioms incident_comparison

end Helmholtz.Direct.Comparison
end
