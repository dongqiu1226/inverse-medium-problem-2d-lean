import WFC2NextDerivative
import HourFFourier

/-! Zero extension into the complex plane fixes the normalization of
the disk Fourier samples. In real dimension two the factor in the
squared norm is (2πh)². -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits

theorem disk_fourier_ae (u : GlobalWave) (hu : Integrable (u : ℂ → ℂ)) :
    ((𝓕 u : GlobalWave) : ℂ → ℂ) =ᵐ[(volume : Measure ℂ)] (𝓕 (u : ℂ → ℂ) : ℂ → ℂ) := by
  have hc : Continuous (𝓕 (u : ℂ → ℂ)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℂ)
      Real.continuous_fourierChar continuous_inner hu
  have ht : 𝓕 (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution (𝓕 u) :=
    Lp.fourier_toTemperedDistribution_eq u
  have tested (p : SchwartzMap ℂ ℂ) :
      (∫ x, p x • (𝓕 u) x) = ∫ x, p x • (𝓕 (u : ℂ → ℂ)) x := by
    calc
      _ = Lp.toTemperedDistribution (𝓕 u) p := (Lp.toTemperedDistribution_apply _ _).symm
      _ = Lp.toTemperedDistribution u (𝓕 p) := by
        rw [← ht, TemperedDistribution.fourier_apply]
      _ = ∫ x, (𝓕 p) x • u x := Lp.toTemperedDistribution_apply _ _
      _ = _ := by
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ ℂ) Real.continuous_fourierChar continuous_inner p.integrable hu
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num)
  · exact hc.locallyIntegrable
  · intro g hg hs
    have h1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
    have h2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    simpa using tested (h1.toSchwartzMap h2)

theorem disk_integrable (u : Waves area) : Integrable (zeroExtend u : ℂ → ℂ) := by
  let K := Metric.closedBall (0:ℂ) 4
  have hi := ((Lp.memLp (zeroExtend u)).locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall (0:ℂ) 4)
  apply (hi.integrable_indicator measurableSet_closedBall).congr
  filter_upwards [ext_zero_global u] with z hz
  by_cases h : z ∈ K
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h,hz h]

theorem sample_at {h : ℝ} (hh : 0 < h) (u : Waves area) (ξ : ℂ) :
    sample 1 h ξ u = 𝓕 (zeroExtend u : ℂ → ℂ) ((2*π*h)⁻¹ • ξ) := by
  rw [sample_integral,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (extend_L2 u)] with z hz
  rw [show zeroExtend u z = extendDisk u z from hz,RCLike.inner_apply,
    real_inner_smul_right,smul_eq_mul]
  simp only [planeProbe,ContinuousMap.one_apply,Complex.ofReal_one,one_mul,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  have hc : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_comm (extendDisk u z)]
  congr 2
  push_cast
  field_simp
  <;> ring

theorem sample_mass {h : ℝ} (hh : 0 < h) (u : Waves area) :
    Integrable (power 1 h u) volume ∧
      (∫ ξ, power 1 h u ξ) = (2*π*h)^2 * ‖u‖^2 := by
  let v := zeroExtend u
  let f := fun ξ => ‖𝓕 (v : ℂ → ℂ) ξ‖^2
  have h₀ : (fun ξ => ‖𝓕 v ξ‖^2) =ᵐ[volume] f := by
    filter_upwards [disk_fourier_ae v (disk_integrable u)] with ξ he
    exact congrArg (fun z : ℂ => ‖z‖^2) he
  have hi : Integrable f := (Lp.memLp (𝓕 v)).norm.integrable_sq.congr h₀
  have hn : ‖𝓕 v‖^2 = ∫ ξ, ‖𝓕 v ξ‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜:=ℝ) (𝓕 v) (𝓕 v)
  rw [integral_congr_ae h₀,Lp.norm_fourier_eq,show ‖v‖ = ‖u‖ from extend_norm u] at hn
  have hd : 0 < 2*π*h := by positivity
  have he : power 1 h u = fun ξ => f ((2*π*h)⁻¹ • ξ) :=
    funext fun ξ => congrArg (fun z : ℂ => ‖z‖^2) (sample_at hh u ξ)
  rw [he]
  refine ⟨hi.comp_smul (inv_ne_zero hd.ne'),?_⟩
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f hd.le,
    Complex.finrank_real_complex,smul_eq_mul,← hn]

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
