import HourDClosed
import CloseDetection

/-!
Transfer the H^{5/2} prior into cyclic Fourier coordinates for
the signed convolution. In two dimensions the dilation Jacobian
cancels the two copies of the angular normalization.
-/
noncomputable section
open Set MeasureTheory Filter FourierTransform
open scoped Real ComplexConjugate
open Helmholtz.Nontrapping
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.PhysicalPrior (vacuum Sobolev)
open Helmholtz.Instability.Strip.Band (transfer angular)
namespace Helmholtz.HourD

theorem direct_cyclic (f : Plane → ℂ) (ξ : Plane) : direct f ξ = 𝓕 f ξ := by
  rw [direct,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [posPhase,← Complex.exp_conj,smul_eq_mul]
  congr 2
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem forward_compact : ForwardCompact := by
  intro f hf u hu
  have he := fourier_ae u (hf.congr hu.symm)
  exact he.trans (ae_of_all _ fun ξ =>
    (Real.fourier_congr_ae hu ξ).trans (direct_cyclic _ _).symm)

theorem bracket_eq (ξ : Plane) : bracket ξ = Real.sqrt (1 + angular ξ ^ 2) := by
  simp [bracket,scaled,angular]

theorem physical_sobolev {p : Data.Medium} {M : ℝ}
    (hM : 0 ≤ M) (h : Sobolev (5/2) M p) : Sobolev52 p.n M := by
  let u := contrast p vacuum
  let f := mediumDifference p vacuum
  let F := mediumProfile p vacuum
  let W (t : ℝ) := Real.sqrt (1+t^2) ^ (2*(5/2:ℝ))
  let g (ξ : Plane) := ((bracket ξ ^ (5/2:ℝ):ℝ):ℂ)*𝓕 f ξ
  have ht : 0 < turn := by unfold turn; positivity
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    (L := innerₗ Plane) Real.continuous_fourierChar continuous_inner
    (difference_integrable p vacuum)
  have hg : Continuous g := by
    unfold g bracket scaled
    fun_prop (disch := norm_num)
  have he (ξ : Plane) : ‖g ξ‖^2 =
      W (angular ξ) * Helmholtz.Instability.Strip.Band.density p vacuum ξ := by
    unfold g
    rw [norm_mul,Complex.norm_real,bracket_eq,
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _),mul_pow,
      ← Real.rpow_mul_natCast (Real.sqrt_nonneg _)]
    rw [show (5/2:ℝ)*((2:ℕ):ℝ) = 2*(5/2:ℝ) by norm_num]
    rfl
  have hi : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
    have hh := ((MeasureTheory.integrable_comp chart
      (priorDensity (5/2) F)).mpr h.1).comp_smul ht.ne'
    refine (hh.const_mul (turn^2)).congr ?_
    filter_upwards with ξ
    change turn^2 * priorDensity (5/2) F (chart (turn • ξ)) = ‖g ξ‖^2
    rw [he]
    unfold priorDensity weight density F mediumProfile
    rw [chart.norm_map,chart.symm_apply_apply,inv_smul_smul₀ ht.ne',norm_smul,Real.norm_of_nonneg ht.le,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),mul_pow turn⁻¹]
    have hang : turn * ‖ξ‖ = angular ξ := by
      change turn * ‖ξ‖ = ‖turn • ξ‖
      rw [norm_smul,Real.norm_of_nonneg ht.le]
    rw [hang]
    change turn^2 * (W (angular ξ)*((turn⁻¹)^2 *
      Helmholtz.Instability.Strip.Band.density p vacuum ξ)) = _
    field_simp
  let w := hi.toLp g
  have hw : (fun ξ => w ξ) =ᵐ[volume] g := hi.coeFn_toLp
  have hu : (fun x => u x) =ᵐ[volume] f := (difference_ae p vacuum).symm
  refine ⟨u,w,hu,?_,?_⟩
  · filter_upwards [hw,forward_compact f (difference_integrable p vacuum) u hu] with ξ hξ hf
    rw [hξ,hf,direct_cyclic]
  apply (sq_le_sq₀ (norm_nonneg _) hM).mp
  refine le_trans ?_ h.2
  change ‖w‖^2 ≤ ∫ z, W ‖z‖ * density (mediumProfile p vacuum) z
  rw [signal_energy,transfer]
  exact le_of_eq (integral_congr_ae (hw.mono fun ξ hξ => by exact (congrArg (fun z : ℂ => ‖z‖^2) hξ).trans (he ξ)))

#print axioms forward_compact
#print axioms physical_sobolev
end Helmholtz.HourD
end
