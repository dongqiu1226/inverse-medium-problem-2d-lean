import Helmholtz.P1S6BumpMask
import Helmholtz.P1S6EmissionGeometry
import Helmholtz.P1S6EmissionConvolution

/-! Lemma 6.3, lines 2513–2555. Class C. Pointwise equality of the masked momentum integral and the spatially truncated Weyl kernel with the precise Fourier normalization. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Emission
open Model Filter
open scoped Topology

open MeasureTheory Complex Cutoff FourierTransform
open scoped Real

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (χ : ContDiffBump (0:E)) {t : ℝ}

def shield (u : E) := χ ((2*π:ℝ)⁻¹ • u)

omit [MeasurableSpace E] [BorelSpace E] in
theorem shield_cont : ContDiff ℝ ∞ (shield χ) :=
  χ.contDiff.comp (contDiff_const.smul contDiff_id)

omit [MeasurableSpace E] [BorelSpace E] in
theorem shield_radius (hr : 2*π*χ.rOut ≤ 1/32) (u : E) (hu : shield χ u ≠ 0) :
    ‖u‖ ≤ 1/32 := by
  have h : (2*π:ℝ)⁻¹ • u ∈ Function.support χ := hu
  rw [χ.support_eq,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg
    (by positivity : 0 ≤ (2*π:ℝ)⁻¹),inv_mul_lt_iff₀ (by positivity)] at h
  exact h.le.trans hr

omit [MeasurableSpace E] [BorelSpace E] in
theorem shield_compact (hr : 2*π*χ.rOut ≤ 1/32) : HasCompactSupport (shield χ) := by
  let := FiniteDimensional.proper ℝ E
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (1/32))
  exact fun u hu => by simpa [Metric.mem_closedBall] using shield_radius χ hr u hu

theorem plane_transform (ht : 0 < t) (u : E) :
    (∫ η, (density χ η:ℂ) * plane t u (t • η)) = (shield χ u:ℂ) := by
  rw [shield,← spatial_profile,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with η
  rw [smul_eq_mul,mul_comm (density χ η:ℂ)]
  congr 1
  dsimp only [plane,osc]
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm η u]
  congr 1
  push_cast
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

def atom (t : ℝ) (a : Slice E) (x y : E) :=
  ∫ ξ, (a (mid x y,ξ):ℂ) * plane t (y-x) ξ

theorem atom_cut {K : Mask E} (hk : Realizes volume (density χ) K)
    {a : Slice E} (ha : Continuous a) (hb : ∃ C, ∀ z, ‖a z‖ ≤ C)
    (ht : 0 < t) (x y : E) (hi : Integrable (fun ξ => a (mid x y,ξ))) :
    atom t (K t a) x y = (shield χ (y-x):ℂ) * atom t a x y := by
  rw [hk t _ ha hb]
  have hd : Continuous (density χ) := Complex.continuous_re.comp (Cutoff.kernel χ).continuous
  have hf : Continuous (fun ξ => a (mid x y,ξ)) := ha.comp (continuous_const.prodMk continuous_id)
  have he := transform_average hd (density_ok χ).integrable hf hi t (y-x)
  rw [plane_transform χ ht] at he
  simpa only [atom,avg,shift,Prod.mk_sub_mk,sub_zero,smul_eq_mul] using he

#print axioms shield_cont
#print axioms shield_radius
#print axioms shield_compact
#print axioms plane_transform
#print axioms atom_cut
end Emission
end Helmholtz.Instability.P1Flow

