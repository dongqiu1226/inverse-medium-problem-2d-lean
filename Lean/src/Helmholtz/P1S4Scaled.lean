import Helmholtz.P1S4Coordinates
import Helmholtz.P1S4BoundAmp

/-! Lemma 4.4, C. Transfer the symbol and its first derivative
to a translated physical state without rescaling the underlying
operator on L². -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mean
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Amplitudes
open scoped Real ContDiff SchwartzMap
namespace Helmholtz.P1S4Centered

def Scaled (p : Plane) (h R A : ℝ) (f : State) : Prop :=
  ∃ b : Plane → ℂ, Bound b R A ∧ tsupport b ⊆ closedBall 0 R ∧
    ∀ᵐ ξ ∂volume, (𝓕 f : State) ξ = phase p ξ * b ((2*π*h) • ξ)

variable {p : Plane} {h R A : ℝ} {f : State}

theorem outside {ξ : Plane} (hh : 0 < h) (hx : R/(2*π*h) < ‖ξ‖) :
    (2*π*h) • ξ ∉ closedBall (0:Plane) R := by
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    not_le,mul_comm]
  exact (div_lt_iff₀ (by positivity)).mp hx

theorem Scaled.packet (hf : Scaled p h R A f) (hh : 0 < h) :
    ∃ w : 𝓢(Plane,ℂ), ⇑f =ᵐ[volume] ⇑(𝓕⁻ w : 𝓢(Plane,ℂ)) ∧
      ∀ i, Supported (shift w p (axis i)) (R/(2*π*h)) (A*(2*π*h)) := by
  obtain ⟨b,hb,hs,h₁⟩ := hf
  let L := (2*π*h) • ContinuousLinearMap.id ℝ Plane
  let B := b ∘ L
  have hd : ContDiff ℝ ∞ B := hb.smooth.comp L.contDiff
  let W := fun ξ => phase p ξ * B ξ
  have hc : ContDiff ℝ ∞ W :=
    (show ContDiff ℝ ∞ (phase p) from (linear p).contDiff.cexp).mul hd
  have hk : HasCompactSupport W := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall
      (0:Plane) (R/(2*π*h)))
    intro ξ hξ
    by_contra hn
    have h₂ : R/(2*π*h) < ‖ξ‖ := by simpa [mem_closedBall] using hn
    have h₃ : b ((2*π*h) • ξ) = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => outside hh h₂ (hs h))
    exact hξ (show phase p ξ * b ((2*π*h) • ξ) = 0 by rw [h₃,mul_zero])
  let w := hk.toSchwartzMap hc
  refine ⟨w,inverse_ae h₁,?_⟩
  intro i
  have he (ξ : Plane) : shift w p (axis i) ξ =
      phase p ξ * fderiv ℝ b (L ξ) (L (axis i)) := by
    rw [shifted (b:=B) (hd.differentiable (by simp)) (fun _ => rfl)]
    rw [show B = b ∘ L from rfl,fderiv_comp ξ (hb.smooth.differentiable (by simp) _)
      (L.differentiableAt),L.fderiv,ContinuousLinearMap.comp_apply]
  have hz (ξ : Plane) (hξ : L ξ ∉ closedBall (0:Plane) R) : shift w p (axis i) ξ = 0 := by
    rw [he,fderiv_of_notMem_tsupport ℝ (fun h => hξ (hs h)),_root_.zero_apply,mul_zero]
  constructor
  · intro ξ
    by_cases hξ : L ξ ∈ closedBall (0:Plane) R
    · rw [mem_closedBall,dist_zero_right] at hξ
      rw [he,norm_mul,norm_phase,one_mul]
      refine ((fderiv ℝ b _).le_opNorm _).trans ?_
      have hl : ‖L (axis i)‖ = 2*π*h := by
        change ‖(2*π*h) • axis i‖ = _
        rw [norm_smul,axis_norm,mul_one,Real.norm_of_nonneg (by positivity)]
      rw [hl]
      exact mul_le_mul_of_nonneg_right (hb.derivative _ hξ) (by positivity)
    rw [hz ξ hξ,norm_zero]
    exact mul_nonneg hb.nonneg (by positivity)
  · exact fun ξ hξ => hz ξ (outside hh hξ)

#print axioms outside
#print axioms Scaled.packet
end Helmholtz.P1S4Centered
end
