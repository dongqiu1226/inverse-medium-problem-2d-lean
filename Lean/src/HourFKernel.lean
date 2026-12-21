import HourFLowPass

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! A direct Fubini calculation for the disk Weyl operator.
PairingTheory fixes the normalization of the ordinary unmasked Weyl
operator on test symbols. It contains no estimate or Fourier tail. -/

def PairingTheory (A : Op ℂ LocalOp) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ q : Slice ℂ, ContDiff ℝ ∞ q → HasCompactSupport q →
    ∀ u : Waves area, ∀ᵐ x ∂area,
      realOp A s q u x = ∫ y, weylKernel s q (coordinates x) (coordinates y) * u y ∂area

def flatDensity (s : ℝ) (u v : Waves area) (p : Disk × Disk) (ξ : ℂ) : ℂ :=
  v p.1 * u p.2 * ((momCap ξ:ℂ) * plane s (coordinates p.2-coordinates p.1) ξ)

theorem density_integrable (s : ℝ) (u v : Waves area) :
    Integrable (Function.uncurry (flatDensity s u v)) ((area.prod area).prod volume) := by
  have hv := (Lp.memLp v).integrable (by norm_num)
  have hu := (Lp.memLp u).integrable (by norm_num)
  have hi : Integrable momCap volume :=
    momCap.continuous.integrable_of_hasCompactSupport momCap.hasCompactSupport
  have hc : Continuous (fun p : (Disk × Disk) × ℂ =>
      (momCap p.2:ℂ) * plane s (coordinates p.1.2-coordinates p.1.1) p.2) := by
    unfold plane osc
    have h₁ := momCap.continuous
    have h₂ := coordinates.continuous
    fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry (flatDensity s u v))
      ((area.prod area).prod volume) :=
    (hv.mul_prod hu).aestronglyMeasurable.comp_fst.mul hc.aestronglyMeasurable
  refine ((hv.norm.mul_prod hu.norm).mul_prod hi.norm).mono' hm ?_
  filter_upwards with p
  simp only [Function.uncurry,flatDensity,norm_mul,Complex.norm_real,plane,osc_norm,mul_one]
  exact le_rfl

theorem spatial_sample (φ : C(ℂ,ℝ)) (s : ℝ) (ξ : ℂ) (u : Waves area) :
    sample φ s ξ u = ∫ x, spatial φ u x * plane s (coordinates x) ξ ∂area := by
  rw [sample,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embed_ae area (probe φ s ξ),pointwise_ae area (value φ) u] with x hx hy
  rw [hx,RCLike.inner_apply,spatial,hy]
  simp only [probe,value,ContinuousMap.coe_mk,map_mul,Complex.conj_ofReal,← Complex.exp_conj,
    Complex.conj_I,plane,osc,Complex.ofReal_neg,Complex.ofReal_div,map_div₀]
  rw [show ((inner ℝ (coordinates x) ξ:ℂ) / (s:ℂ)) * (-Complex.I) =
    -((inner ℝ (coordinates x) ξ:ℂ)) * (Complex.I / (s:ℂ)) by ring]
  ring

theorem split_phase (s : ℝ) (x y ξ : ℂ) :
    plane s (y-x) ξ = plane s x (-ξ) * plane s y ξ := by
  unfold plane osc
  simp only [← Complex.exp_add,inner_sub_left,inner_neg_right]
  congr 1
  push_cast
  ring

theorem density_factor (φ ψ : C(ℂ,ℝ)) (s : ℝ) (u v : Waves area) (ξ : ℂ) :
    (∫ p, flatDensity s (spatial φ u) (spatial ψ v) p ξ ∂area.prod area) =
      (momCap ξ:ℂ) * cross φ ψ s u v (-ξ) := by
  rw [cross,neg_neg,spatial_sample,spatial_sample,
    mul_comm (∫ x, spatial φ u x * plane s (coordinates x) ξ ∂area),
    ← integral_prod_mul (fun x => spatial ψ v x * plane s (coordinates x) (-ξ))
      (fun y => spatial φ u y * plane s (coordinates y) ξ),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [flatDensity,split_phase]
  ring

theorem flat_mid (x y : Disk) : diskCap (mid (coordinates x) (coordinates y)) = 1 := by
  have hu : ‖coordinates x‖ ≤ 4 := by simpa only [coordinates,dist_zero_right] using! Metric.mem_closedBall.mp x.property
  have hv : ‖coordinates y‖ ≤ 4 := by simpa only [coordinates,dist_zero_right] using! Metric.mem_closedBall.mp y.property
  apply diskCap.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,mid,norm_smul,Real.norm_of_nonneg (by positivity)]
  change (2:ℝ)⁻¹ * ‖coordinates x + coordinates y‖ ≤ 4
  linarith [norm_add_le (coordinates x) (coordinates y)]

def normalization (s : ℝ) := (((2*π)^2)⁻¹*(s^2)⁻¹ : ℝ)

theorem flat_kernel {A : Op ℂ LocalOp} (P : PairingTheory A) {s : ℝ} (hs : 0 < s)
    (u v : Waves area) :
    bilinear (realOp A s flatBand u) v =
      (normalization s : ℂ) * ∫ ξ, ∫ p, flatDensity s u v p ξ ∂area.prod area := by
  have hi := density_integrable s u v
  rw [← integral_integral_swap (f:=flatDensity s u v) hi]
  erw [integral_prod _ hi.integral_prod_left]
  rw [bilinear,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [P s hs _ flat_smooth flat_compact u] with x hx
  rw [hx,← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [weylKernel,atom,flatBand,flat_mid,one_mul,Complex.real_smul,normalization,
    Function.uncurry,flatDensity,integral_const_mul]
  ring

theorem flat_pair {A : Op ℂ LocalOp} (P : PairingTheory A) {s : ℝ} (hs : 0 < s)
    (φ ψ : C(ℂ,ℝ)) (u v : Waves area) :
    bilinear (realOp A s flatBand (spatial φ u)) (spatial ψ v) =
      (normalization s : ℂ) * ∫ ξ in freqBall, (momCap ξ:ℂ)*cross φ ψ s u v (-ξ) := by
  rw [flat_kernel P hs]
  simp_rw [density_factor]
  have hz : ∀ ξ ∉ freqBall, (momCap ξ:ℂ)*cross φ ψ s u v (-ξ) = 0 := by
    intro ξ hξ
    rw [freqBall,Metric.mem_closedBall,not_le] at hξ
    rw [momCap.zero_of_le_dist hξ.le,Complex.ofReal_zero,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
