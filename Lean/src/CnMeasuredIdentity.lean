import CnOutgoingLimit

/-!
Equation (identity), lines 493–505. Start with the one-variable Hankel
limit, the volume equation for one scatterer and the very same Pattern that
defines the far datum. No two-medium identity or angular estimate is assumed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Optimality.AngularParity (farConstant)
open Helmholtz.Optimality.AngularParity.Disk
  (normalizedRadial hankelLead scaledGreen farGreen green)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unit_green)


def OutgoingHankel (H : Profile) :=
  Tendsto (normalizedRadial H) atTop (𝓝 hankelLead)

variable {H : Profile} {F : Forward} {n m : Medium} {k α θ : ℝ}
variable {u : Field} {U V : TotalField} {A : Slice}

theorem volume_limit (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hasym : OutgoingHankel H) (hk : 0 < k) (hn : OriginalMedium n)
    (hu : OutgoingSolution n k α u) (θ : ℝ) :
    Tendsto (fun r ↦ extractTrace k (u-inc k α) r (opposite θ))
      atTop (𝓝 (farConstant k*moment n k u θ)) := by
  have hc := density_cont hn hu.1.1.continuous
  have hi := (spatial_integrable hc).norm
  let M := ∫ y, ‖densitySource n u y‖ ∂unitDisk
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/(M+1)
  have hδ : 0 < δ := div_pos he (by positivity)
  have hδ' : δ*M < ε := by
    have h₀ : δ*(M+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),unit_green hasym hk hk hδ] with r hr hR
  obtain ⟨hj,hj'⟩ := scaled_pair h d hl hk hn hu r (opposite θ)
  have ha := (spatial_integrable (hc.mul (incident_smooth k θ).continuous)).const_mul
    (farConstant k)
  simp only [Pi.mul_apply] at ha
  rw [dist_eq_norm,hj',moment,← integral_const_mul,← integral_sub hj ha]
  apply lt_of_le_of_lt _ hδ'
  unfold M
  rw [← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (hj.sub ha).norm (hi.const_mul _)
  unfold unitDisk
  filter_upwards [ae_restrict_mem ball_meas] with y hy
  have hb := hR k ⟨le_rfl,le_rfl⟩ (opposite θ) y hy
  rw [far_reversal] at hb
  simp only [Pi.sub_apply,kernel_conversion hk hr H (opposite θ) hy]
  rw [show farConstant k*(densitySource n u y*inc k θ y) =
    farConstant k*inc k θ y*densitySource n u y by ring,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem far_moment (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hasym : OutgoingHankel H) (hk : 0 < k) (hn : OriginalMedium n)
    (hu : OutgoingSolution n k α u) (ha : Pattern k (u-inc k α) A) (θ : ℝ) :
    A (opposite θ) = farConstant k*moment n k u θ := by
  have ht : Tendsto (fun r ↦ extractTrace k (u-inc k α) r (opposite θ))
      atTop (𝓝 (A (opposite θ))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [uniform_trace ha he] with r hr
    rw [dist_eq_norm]
    exact hr _
  exact tendsto_nhds_unique ht (volume_limit h d hl hasym hk hn hu θ)

theorem data_identity (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hasym : OutgoingHankel H) (hk : 0 < k)
    (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Physical F n k U) (hv : Physical F m k V) (β α : ℝ) :
    F n k (opposite β) α-F m k (opposite β) α =
      farConstant k * pair n m (fun x ↦ U x β) (fun x ↦ V x α) := by
  have h₁ := far_moment h d hl hasym hk hn (hu α).1 (hu α).2 β
  have h₂ := far_moment h d hl hasym hk hm (hv α).1 (hv α).2 β
  have hh := cross_incidences h d hl hk hn hm (hu β).1 (hv α).1
  have he := same_incidences h d hl hk hn (hu β).1 (hu α).1
  rw [he,moment_scale,moment_scale,← mul_sub] at hh
  have hc := mul_left_cancel₀ (pow_ne_zero 2 (show (k:ℂ) ≠ 0 by exact_mod_cast hk.ne')) hh
  rw [h₁,h₂,← mul_sub,hc]

#print axioms volume_limit
#print axioms far_moment
#print axioms data_identity

end Helmholtz.Direct.Comparison
end
