import HourBEntry
import HourSmoothing
import HourABlock

/- §5. The weak norm used by the ray estimates is in cyclic coordinates.
   We keep the factor 2π when converting the cutoff symbol. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open MeasureTheory FourierTransform Metric Filter
open Helmholtz.Nontrapping Helmholtz.Interfaces Helmholtz.Simple.Upper
open Helmholtz.Data (Medium energyError uniformError)
open scoped Real Topology
local notation "Pt" => Helmholtz.Data.Plane

def slice (f : Pt → ℂ) (R : ℝ) (ξ : Pt) := cut (R⁻¹ • ξ) * 𝓕 f ξ

theorem to_slice {f : Pt → ℂ} (hi : Integrable f) {R : ℝ} (hr : 0 < R) (x : Pt) :
    lowPart f x R = 𝓕⁻ (slice f R) x := by
  let G := fun ξ => Real.fourierChar (-inner ℝ ξ (-x)) • slice f R ξ
  have hc : (∫ ξ, G ξ) = R^2 • ∫ η : Pt, G (R • η) := by
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Pt)
      (fun η => G (R • η)) hr.le
    simpa only [smul_inv_smul₀ hr.ne',show Module.finrank ℝ Pt = 2 from
      finrank_euclideanSpace_fin] using h
  rw [lowPart_dual hi x hr,Real.fourierInv_eq_fourier_neg,Real.fourier_eq]
  change _ = ∫ ξ, G ξ
  rw [hc,← integral_smul]
  apply integral_congr_ae
  filter_upwards with η
  let g := f ∘ (fun y : Plane => y+x)
  have hscale : 𝓕 (shifted f x R) η = R^2 • 𝓕 g (R • η) := by
    let F (y : Plane) := Real.fourierChar (-inner ℝ y (R • η)) • g y
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane) F hr.le
    rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin] at h
    rw [Real.fourier_eq, Real.fourier_eq]
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards with y
    unfold F
    rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hr.ne'] <;> rfl
  have hshift : 𝓕 g (R • η) = Real.fourierChar (inner ℝ x (R • η)) • 𝓕 f (R • η) :=
    congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      volume (innerₗ Plane) f x) (R • η)
  rw [hscale,hshift]
  simp only [G,slice,inv_smul_smul₀ hr.ne',inner_neg_right,neg_neg,real_inner_comm (R • η) x,
    Circle.smul_def,Complex.real_smul,smul_eq_mul]
  ring

theorem slice_cont {f : Pt → ℂ} (hi : Integrable f) (R : ℝ) :
    Continuous (slice f R) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ Pt) Real.continuous_fourierChar
      continuous_inner hi
  have hcut : Continuous cut := bump.continuous
  exact (hcut.comp ((continuous_const (y := R⁻¹)).smul (continuous_id (X := Pt)))).mul hc

theorem slice_zero {R : ℝ} (hr : 0 < R) (f : Pt → ℂ) (ξ : Pt)
    (hξ : 2*R ≤ turn*‖ξ‖) : slice f R ξ = 0 := by
  unfold slice
  rw [cut_support hr (R⁻¹ • ξ) ?_,zero_mul]
  rw [mul_smul,smul_inv_smul₀ hr.ne',mem_ball,dist_zero_right,chart.norm_map,
    norm_smul,Real.norm_of_nonneg (by unfold turn; positivity),not_lt]
  exact hξ

theorem slice_compact {R : ℝ} (hr : 0 < R) (f : Pt → ℂ) :
    HasCompactSupport (slice f R) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Pt) (2*R/turn))
  intro ξ hξ
  apply slice_zero hr
  rw [mul_comm turn]
  exact (div_le_iff₀ (by unfold turn; positivity : 0 < turn)).mp
    (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hξ)).le

theorem slice_energy {r R : ℝ} (hr : 0 < r) (hR : 1 ≤ R) (hrR : r ≤ R)
    (a b : Medium) :
    (∫ ξ, ‖slice (mediumDifference a b) r ξ‖^2) ≤ 3*R*(weakError a b)^2 := by
  have h₁ := difference_integrable a b
  have h₂ := h₁.congr (difference_ae a b)
  have h₃ : MemLp (slice (mediumDifference a b) r) 2 volume :=
    (slice_cont h₁ r).memLp_of_hasCompactSupport
      (slice_compact hr _)
  have hf := fourier_ae (Nontrapping.contrast a b) h₂
  have hi := halfDensity_integrable (Upper.contrast a b)
  have h0 : ∀ ξ, 0 ≤ halfDensity (Upper.contrast a b) ξ := fun _ => by
    unfold halfDensity
    positivity
  rw [weakError,negativeHalf,Real.sq_sqrt (integral_nonneg h0),← integral_const_mul]
  refine integral_mono_ae h₃.norm.integrable_sq (hi.const_mul _) ?_
  filter_upwards [hf] with ξ he
  rcases le_or_gt (2*r) (turn*‖ξ‖) with h|h
  · rw [slice_zero hr _ ξ h,norm_zero,zero_pow (by decide)]
    exact mul_nonneg (by linarith) (h0 ξ)
  have ht : 0 < turn := by unfold turn; positivity
  have hw : Real.sqrt (1+(turn*‖ξ‖)^2) ≤ 3*R := by
    apply Real.sqrt_le_iff.mpr
    have hx : 0 ≤ turn*‖ξ‖ := by positivity
    exact ⟨by linarith,by nlinarith [sq_nonneg (R-1),mul_nonneg (show 0 ≤ 2*R-turn*‖ξ‖ by linarith) (show 0 ≤ 2*R+turn*‖ξ‖ by positivity)]⟩
  change ‖slice _ _ ξ‖^2 ≤ 3*R * (‖(𝓕 (Nontrapping.contrast a b) : Signal) ξ‖^2 /
    Real.sqrt (1+(turn*‖ξ‖)^2))
  rw [he,Real.fourier_congr_ae (difference_ae a b).symm,slice,norm_mul]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (cut_unit _)) 2).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (3*R)]
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

def weakCost (a b : Medium) (R : ℝ) := Real.sqrt 3 * R^((1:ℝ)/2) * weakError a b

theorem low_signal {r R : ℝ} (hr : 0 < r) (hR : 1 ≤ R) (hrR : r ≤ R)
    (a b : Medium) : ∃ u : Signal, ‖u‖ ≤ weakCost a b R ∧
      (u : Pt → ℂ) =ᵐ[volume] fun x => lowPart (mediumDifference a b) x r := by
  let f := mediumDifference a b
  let g := fun ξ => slice f r (-ξ)
  have hh := difference_integrable a b
  have hc : Continuous g := (slice_cont hh r).comp continuous_neg
  have hi : Integrable g :=
    ((slice_cont hh r).integrable_of_hasCompactSupport (slice_compact hr f)).comp_neg
  have hi₂ : Integrable (fun ξ => ‖g ξ‖^2) :=
    ((show MemLp (slice f r) 2 volume from
      (slice_cont hh r).memLp_of_hasCompactSupport (slice_compact hr f)).norm.integrable_sq).comp_neg
  have hm : MemLp g 2 volume := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr hi₂
  let v : Signal := hm.toLp g
  have hv : (v : Pt → ℂ) =ᵐ[volume] g := hm.coeFn_toLp
  refine ⟨𝓕 v,?_,?_⟩
  · rw [Lp.norm_fourier_eq]
    have hp := weak_nonneg a b
    unfold weakCost
    apply le_of_sq_le_sq _ (by positivity)
    rw [signal_energy,mul_pow,mul_pow,← Real.sqrt_eq_rpow,Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by linarith : 0 ≤ R)]
    refine le_trans (le_of_eq ?_) (slice_energy hr hR hrR a b)
    rw [← integral_neg_eq_self (fun ξ => ‖slice f r ξ‖^2) volume]
    apply integral_congr_ae
    filter_upwards [hv] with ξ hξ
    rw [hξ]
  · filter_upwards [fourier_ae v (hi.congr hv.symm)] with x hx
    rw [hx,Real.fourier_congr_ae hv,to_slice hh hr,Real.fourierInv_eq_fourier_comp_neg]

end Helmholtz.Simple.Diff
end
