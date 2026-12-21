import HourScalarWindow

/- Use the operator-valued time integral itself. This avoids any
identification of the angular representatives at exceptional points
of the spectral measure. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Real Topology InnerProduct ContDiff
open Helmholtz.P1S4Profile Helmholtz.P1S4Calculus
open Helmholtz.P1S4Actual (fixedRow)
open Helmholtz.P1S4Evolution (wave wave_continuous)
open Helmholtz.P1S4Resolvent (resolvent operator)
open Helmholtz.ShortSymbol (Symbol)

variable {χ «ω» : ℝ → ℝ} {h E δ : ℝ} {J : Op}

def driven (J : Op) (χ «ω» : ℝ → ℝ) (h E t : ℝ) :=
  oscillate «ω» h E t • propagator J χ h t

def response (J : Op) (χ «ω» : ℝ → ℝ) (h E : ℝ) :=
  ∫ t, driven J χ «ω» h E t

theorem driven_integrable (H : Profile χ) (hw : Continuous «ω») (hk : HasCompactSupport «ω»)
    (hj : IsSelfAdjoint J) (hh : 0 < h) (E : ℝ) : Integrable (driven J χ «ω» h E) := by
  obtain ⟨q,g,hg⟩ := H.clock
  have he (t : ℝ) : propagator J χ h t =
      J * (P1S4Evolution.wave (P1S4Evolution.smooth J q) (-(t/h)) * P1S4Evolution.smooth J g) := by
    simpa only [show -h * (-(t/h)) = t by field_simp] using hg.factor hj hh (-(t/h))
  have hu : Continuous (propagator J χ h) := by
    rw [funext he]
    exact continuous_const.mul (((wave_continuous _).comp
      ((continuous_id.div_const h).neg)).mul continuous_const)
  have hc : Continuous (driven J χ «ω» h E) :=
    (show Continuous (oscillate «ω» h E) by unfold oscillate; fun_prop).smul hu
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hk.isCompact
  intro t ht
  have he' : «ω» t = 0 := by by_contra hn;exact ht (subset_tsupport _ hn)
  simp [driven,oscillate,he']

theorem response_eq (H : Profile χ) (hw : Continuous «ω») (hk : HasCompactSupport «ω»)
    (hj : IsSelfAdjoint J) (h E : ℝ) :
    response J χ «ω» h E = cfc (fun z => ∫ t, packet χ «ω» h E t z) J := by
  obtain ⟨C,hC,hb⟩ := P1S4Calculus.uniform H.smooth.continuous H.compact
  have hi := (show Integrable «ω» from hw.integrable_of_hasCompactSupport hk).norm.mul_const C
  have bound : ∀ᵐ t : ℝ ∂volume, ∀ z ∈ spectrum ℂ J,
      ‖packet χ «ω» h E t z‖ ≤ ‖«ω» t‖ * C := by
    filter_upwards with t z _
    rw [packet,oscillate,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hb h t z) (norm_nonneg _)
  rw [cfc_integral (packet χ «ω» h E) _ J (packet_cont H hw h E).continuousOn bound
    hi.hasFiniteIntegral hj.isStarNormal]
  apply integral_congr_ae
  filter_upwards with t
  unfold packet driven propagator
  rw [cfc_const_mul _ (time χ h t) J
    (continuous_time H.smooth.continuous H.compact H.positive h t).continuousOn]

theorem response_decay {U : Set ℝ} (H : Profile χ) (hd : 0 < δ) (hg : Gap χ U δ)
    (hw : ContDiff ℝ ∞ «ω») (hk : HasCompactSupport «ω») (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ J : Op, IsSelfAdjoint J → ∀ h : ℝ, 0 < h → ∀ E ∉ U,
      ‖response J χ «ω» h E‖ ≤ D*h^n/(1+|E|)^n := by
  obtain ⟨D,hD,h⟩ := scalar_decay H hd hg hw hk n
  refine ⟨D,hD,fun J hj s hs E he => ?_⟩
  rw [response_eq H hw.continuous hk hj]
  exact norm_cfc_le (by positivity) (fun z _ => (le_div_iff₀ (by positivity)).mpr (h s hs E he z))

theorem response_matrix (H : Profile χ) (hw : Continuous «ω») (hk : HasCompactSupport «ω»)
    (m : ℝ → Plane → ℝ) (hj : IsSelfAdjoint (P1S4Resolvent.resolvent (m h) h))
    (hh : 0 < h) (E : ℝ) (b d : Symbol) (x y : Plane) :
    timeKernel h «ω» (fieldKernel m b d χ h) E x y =
      ((2*π*h:ℝ):ℂ)⁻¹ * inner ℂ (fixedRow b h x)
        (response (P1S4Resolvent.resolvent (m h) h) χ «ω» h E (fixedRow d h y)) := by
  let P := ((innerSL ℂ (fixedRow b h x)).comp
    (ContinuousLinearMap.apply ℂ Signal (fixedRow d h y))).restrictScalars ℝ
  have hi := driven_integrable H hw hk hj hh E
  have he := (P.integral_comp_comm hi).symm
  change inner ℂ (fixedRow b h x) (response (P1S4Resolvent.resolvent (m h) h) χ «ω» h E (fixedRow d h y)) =
    ∫ t, inner ℂ (fixedRow b h x) (driven (P1S4Resolvent.resolvent (m h) h) χ «ω» h E t (fixedRow d h y)) at he
  rw [timeKernel,he]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [driven,ContinuousLinearMap.smul_apply,inner_smul_right]
  rfl

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
