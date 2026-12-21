import HourSource

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.Nontrapping (chart)
open Helmholtz.Optimality.AngularParity (farConstant turn)
open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas farGreen)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_green)
open Helmholtz.Direct.Acoustic (inc)
namespace Helmholtz.Instability.P1HS.Cone.Source
local notation "Pt" => Helmholtz.Data.Plane
local notation "ray" => Helmholtz.Optimality.AngularParity.Disk.axis
variable {k : ℝ} {H : Radial.Profile} {g : ℂ → ℂ}

theorem conjugate_plane (k θ : ℝ) (x : Pt) :
    conj (Acoustic.incident k θ x) =
      turn (-(k*Helmholtz.Optimality.AngularParity.Disk.projection θ x)) := by
  rw [incident_eq,inc,turn,turn,← Complex.exp_conj]
  simp [mul_neg]

theorem far_identity (hk : 0 < k) (θ : ℝ) (x : Pt) :
    farGreen k θ x = ScatteringPhysical.coeff k * conj (Acoustic.incident k θ x) := by
  rw [farGreen,conjugate_plane,far_constant hk]

theorem trace_integral (H : Radial.Profile) (k θ r : ℝ)
    (hg : ∀ z, 1/2 < ‖z‖ → g z = 0) :
    Acoustic.demodulated k (freeField H k (forcing k g)) θ r =
      ∫ y, outgoingScale k r * (freeKernel H k (r • ray θ) y * (k:ℂ)^2) *
        g (chart y) ∂unitDisk := by
  rw [normalized_eq,free_on_unit H k (inside hg k),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold forcing outgoingScale
  ring

theorem limit (c : ClassicalFacts H) (hk : 0 < k)
    (hc : Continuous g) (hg : ∀ z, 1/2 < ‖z‖ → g z = 0) (θ : ℝ) :
    Tendsto (Acoustic.demodulated k (freeField H k (forcing k g)) θ) atTop
      (𝓝 (∫ y, farGreen k θ y * g (chart y) ∂unitDisk)) := by
  have hcc : Continuous (fun x => g (chart x)) := hc.comp chart.continuous
  have hi := (spatial_integrable hcc).norm
  have hc' : Continuous (fun x => conj (Acoustic.incident k θ x)) := by
    rw [incident_eq]
    exact (incident_smooth k θ).continuous.star
  have hf : Continuous (farGreen k θ) := by
    rw [show farGreen k θ = _ from funext (far_identity hk θ)]
    exact continuous_const.mul hc'
  have ha : Integrable (fun y => farGreen k θ y * g (chart y)) unitDisk :=
    spatial_integrable (hf.mul hcc)
  let M := ∫ x, ‖g (chart x)‖ ∂unitDisk
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/(M+1)
  have hδ : 0 < δ := div_pos he (by positivity)
  have hδ' : δ*M < ε := by
    have h₀ : δ*(M+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),unit_green c.hankel hk hk hδ] with r hr hR
  obtain ⟨L,hL⟩ := cap_unit hcc
  have hj : Integrable (fun y => outgoingScale k r *
      (freeKernel H k (r • ray θ) y * (k:ℂ)^2) * g (chart y)) unitDisk :=
    (((kernel_unit c.nicholson c.relations hk _).mul_const ((k:ℂ)^2)).const_mul
      (outgoingScale k r)).mul_bdd hcc.aestronglyMeasurable hL
  rw [dist_eq_norm,trace_integral H k θ r hg,← integral_sub hj ha]
  apply lt_of_le_of_lt _ hδ'
  unfold M
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hj.sub ha).norm (hi.const_mul _) ?_)
  unfold unitDisk
  filter_upwards [ae_restrict_mem ball_meas] with y hy
  simp only [Pi.sub_apply,kernel_conversion hk hr H θ hy,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hR k ⟨le_rfl,le_rfl⟩ θ y hy) (norm_nonneg _)

theorem disk_change (a : ℂ → ℂ) (hg : ∀ z, 1/2 < ‖z‖ → g z = 0) :
    (∫ y, a (coordinates y) * g (coordinates y) ∂area) =
      ∫ x : Pt, a (chart x) * g (chart x) := by
  let G := fun z => a z * g z
  have hz : ∀ z ∉ Metric.closedBall (0:ℂ) 4, G z = 0 := by
    intro z h
    have : 4 < ‖z‖ := by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using h
    unfold G
    rw [hg _ (by linarith),mul_zero]
  change (∫ y, G (coordinates y) ∂area) = ∫ x, G (chart x)
  rw [← coord_embed.measurableEmbedding.integral_map G,coord_area,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz,MeasureTheory.integral_comp chart]

theorem observed (hk : 0 < k) (hg : ∀ z, 1/2 < ‖z‖ → g z = 0)
    {f : Waves area} (hf : (f : Disk → ℂ) =ᵐ[area] fun y => g (coordinates y)) (θ : ℝ) :
    ScatteringPhysical.coeff k *
      (∫ y, conj (Acoustic.incident k θ (chart.symm (coordinates y))) * f y ∂area) =
      ∫ y, farGreen k θ y * g (chart y) ∂unitDisk := by
  let a := fun z => conj (Acoustic.incident k θ (chart.symm z))
  have h : (∫ y, a (coordinates y)*f y ∂area) = ∫ y, a (coordinates y)*g (coordinates y) ∂area := by
    apply integral_congr_ae
    filter_upwards [hf] with y hy
    rw [hy]
  change ScatteringPhysical.coeff k * (∫ y, a (coordinates y)*f y ∂area) = _
  rw [h,disk_change a hg,← integral_const_mul]
  refine (InUnit.integral (f := fun y => ScatteringPhysical.coeff k * (a (chart y) * g (chart y)))
    ?_).trans ?_
  · intro x hx
    dsimp only
    rw [hg (chart x) (by rw [chart.norm_map]; linarith),mul_zero,mul_zero]
  · apply integral_congr_ae
    filter_upwards with y
    rw [far_identity hk]
    simp only [a,chart.symm_apply_apply,mul_assoc]

end Helmholtz.Instability.P1HS.Cone.Source
end
