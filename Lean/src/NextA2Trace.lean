import TimeRepresentative
import NextA2Optical
import ShellDirections
import WFB1Convolution

/-! Appendix A, line Fourier transform, its normalization, and the
directional derivative of the full transform in a rotated frame. -/
noncomputable section
open Set Filter MeasureTheory FourierTransform
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Nontrapping.EscapeGraph
  (posPhase inverseIntegral directional inverse_direction phaseRate)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (direct)
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

theorem trace_transform (f : ℝ → ℂ) : transform f = 𝓕 f := by
  funext ξ
  rw [transform,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [character,Real.inner_apply,smul_eq_mul]
  congr 2
  push_cast
  ring

theorem inversion_rule : Inversion := by
  intro f hc hi hu y
  rw [trace_transform] at hu ⊢
  have he := congrFun (hc.fourierInv_fourier_eq hi hu) y
  rw [Real.fourierInv_eq'] at he
  refine he.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with η
  rw [character,Real.inner_apply,smul_eq_mul]
  congr 2
  push_cast
  ring

abbrev LineSignal := Lp ℂ 2 (volume : Measure ℝ)

theorem line_energy (u : LineSignal) : ‖u‖ ^ 2 = ∫ t : ℝ, ‖u t‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) u u)

theorem plancherel_rule : Plancherel := by
  intro f hc hi hs
  simp_rw [trace_transform]
  have hl : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr hs
  let u : LineSignal := hl.toLp _
  have hu : (u : ℝ → ℂ) =ᵐ[volume] f := hl.coeFn_toLp
  have hv : ((𝓕 u : LineSignal) : ℝ → ℂ) =ᵐ[volume] (𝓕 f : ℝ → ℂ) :=
    (Helmholtz.WaveWindow.FirstWave.TimeRepresentative.lp_agreement u (hi.congr hu.symm)).trans (ae_of_all _ fun ξ => Real.fourier_congr_ae hu ξ)
  have hw : (fun ξ => ‖(𝓕 u : LineSignal) ξ‖^2) =ᵐ[volume] fun ξ => ‖𝓕 f ξ‖^2 := by
    filter_upwards [hv] with ξ hξ
    rw [hξ]
  refine ⟨((Lp.memLp (𝓕 u)).norm.integrable_sq).congr hw,?_⟩
  rw [← integral_congr_ae hw,← line_energy,Lp.norm_fourier_eq,line_energy]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]

theorem mollifier_rule : SmoothDerivative := by
  intro f ρ hf _ hρ ε _ x v
  exact Helmholtz.Paper.WKB.WFB1.blend_right hρ.1.continuous hρ.2 hf ε x v

theorem trace_total {f : Fn} (hc : Continuous f) (hs : HasCompactSupport f)
    (O : Frame) (ξ η : ℝ) : total O f ξ η = direct (lifted f) (point O ξ η) :=
  (total_hat hc (hc.integrable_of_hasCompactSupport hs) O ξ η).trans
    (Helmholtz.HourD.angular_direct _ _).symm

theorem direct_inverse (g : Plane → ℂ) (ξ : Plane) :
    direct g ξ = inverseIntegral g (-ξ) := by
  rw [direct,inverseIntegral]
  apply integral_congr_ae
  filter_upwards with x
  rw [posPhase,posPhase,← Complex.exp_conj,inner_neg_left,real_inner_comm]
  congr 2
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem directional_lift {f : Fn} (hf : test f) (v : Plane) :
    lifted (route v f) = directional v (lifted f) := by
  funext x
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    (hf.1.differentiable (by simp) x).hasFDerivAt
  change _ = fderiv ℝ (Complex.ofRealCLM ∘ f) x v
  rw [hd.fderiv]
  <;> rfl

theorem differentiation_rule : Differentiation := by
  intro f hf v O ξ η
  have hr := test_route hf v
  have hd : ContDiff ℝ ∞ (lifted f) := Complex.ofRealCLM.contDiff.comp hf.1
  have hs : HasCompactSupport (lifted f) := hf.2.comp_left Complex.ofReal_zero
  rw [trace_total hr.1.continuous hr.2,trace_total hf.1.continuous hf.2,
    direct_inverse,direct_inverse,directional_lift hf,inverse_direction hd hs]
  congr 1
  rw [phaseRate,symbol,inner_neg_left,real_inner_comm]
  push_cast
  ring

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
