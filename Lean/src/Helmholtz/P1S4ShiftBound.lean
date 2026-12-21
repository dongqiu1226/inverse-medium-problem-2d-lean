import Helmholtz.P1S4Centered
import Helmholtz.P1S4Mean

/-! Lemma 4.4, C. A frequency ball of radius R/h and a
derivative bound h B give an L² first moment of constant size
and a pointwise first moment of order h⁻¹. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mean
open scoped Real SchwartzMap
namespace Helmholtz.P1S4Centered

def Supported (w : 𝓢(Plane,ℂ)) (r A : ℝ) :=
  (∀ ξ, ‖w ξ‖ ≤ A) ∧ (∀ ξ, r < ‖ξ‖ → w ξ = 0)

variable {w : 𝓢(Plane,ℂ)} {A r : ℝ}

theorem inverse_ae {u : State} (he : ⇑(𝓕 u : State) =ᵐ[volume] ⇑w) :
    ⇑u =ᵐ[volume] ⇑(𝓕⁻ w : 𝓢(Plane,ℂ)) := by
  have h := P1Quarter.inverse_rep (𝓕 u) (w.integrable.congr he.symm)
  rw [fourierInv_fourier_eq] at h
  rw [SchwartzMap.fourierInv_coe]
  filter_upwards [h] with x hx
  rw [hx,Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_congr_ae he _

theorem Supported.inv_bound (hw : Supported w r A) (hr : 0 < r) (x : Plane) :
    ‖(𝓕⁻ w) x‖ ≤ A * area r := by
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg]
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
  have he : (∫ ξ, ‖w ξ‖) = ∫ ξ in closedBall 0 r, ‖w ξ‖ := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards with ξ
    by_cases hn : ξ ∈ closedBall 0 r
    · rw [indicator_of_mem hn]
    · rw [indicator_of_notMem hn,hw.2 _ (by simpa [mem_closedBall] using hn),norm_zero]
  rw [he,← volume_eq (0:Plane) hr]
  refine (integral_mono w.integrable.norm.integrableOn (integrableOn_const
    (isCompact_closedBall _ _).measure_lt_top.ne) (fun ξ => hw.1 ξ)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]

theorem Supported.inv_l2 (hw : Supported w r A) (hr : 0 < r) :
    ∃ u : State, ⇑u =ᵐ[volume] ⇑(𝓕⁻ w : 𝓢(Plane,ℂ)) ∧ ‖u‖ ≤ A * (r*Real.sqrt unitArea) := by
  let z : State := w.toLp 2 volume
  have he : ⇑z =ᵐ[volume] ⇑w := w.coeFn_toLp 2 volume
  refine ⟨𝓕⁻ z,inverse_ae (by rw [fourier_fourierInv_eq]; exact he),?_⟩
  have ht : ‖test 0 r‖ = r*Real.sqrt unitArea := by
    rw [norm_test 0 hr,area,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
  rw [← Lp.norm_fourier_eq,fourier_fourierInv_eq,← ht]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [he,value 0 r] with ξ hξ h₁
  rw [hξ,h₁]
  by_cases hn : ξ ∈ closedBall 0 r
  · rw [indicator_of_mem hn,norm_one,mul_one]
    exact hw.1 ξ
  · rw [indicator_of_notMem hn,hw.2 _ (by simpa [mem_closedBall] using hn),norm_zero,mul_zero]

#print axioms inverse_ae
#print axioms Supported.inv_bound
#print axioms Supported.inv_l2
end Helmholtz.P1S4Centered
end
