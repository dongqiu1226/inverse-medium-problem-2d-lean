import Helmholtz.P1S4Modulation
import Helmholtz.P1S4Weight

/-! Lemma 4.2, C. Identify the free resolvent, including its
noncompact Fourier support, using the project Fourier convention
for L² and the inverse integral on L¹. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mode
open scoped Real ComplexConjugate
namespace Helmholtz.P1S4Resolvent

structure Read (K : Op) (u : Plane → State) (D : ℝ) : Prop where
  continuous : Continuous u
  bound : ∀ x, ‖u x‖ ≤ D
  acts : ∀ f : State, ⇑(K f) =ᵐ[volume] fun x => inner ℂ (u x) f

variable {h C : ℝ} {K : Op} {a : Plane → ℂ}

theorem modulation (hc : Continuous a) (ha : MemLp a 2 volume)
    (g f : State) (he : ∀ᵐ ξ ∂volume, g ξ = a ξ * (𝓕 f : State) ξ) (x : Plane) :
    𝓕⁻ (⇑g) x = inner ℂ (packet hc ha x) (𝓕 f) := by
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,packet_ae hc ha x] with ξ hξ hp
  rw [hξ,hp,RCLike.inner_apply,amplitude,starRingEnd_self_apply]
  simp only [mode,inner_neg_right,neg_neg,real_inner_comm ξ,Circle.smul_def,smul_eq_mul]
  ring

theorem Free.read (hk : Free C h K) (hc : 0 < C) (hh : 0 < h) :
    ∃ u, Read K u (area C / h) := by
  have h₁ := weight_cont h hc
  have h₂ := weight_mem hc hh
  let F := Lp.fourierTransformₗᵢ Plane ℂ
  let u := fun x => F.symm (packet h₁ h₂ x)
  refine ⟨u,F.symm.continuous.comp (packet_cont h₁ h₂),?_,?_⟩
  · intro x
    rw [show u x = F.symm (packet h₁ h₂ x) from rfl,F.symm.norm_map]
    exact (norm_packet h₁ h₂ x).trans_eq (norm_weight hc hh)
  intro f
  have hi : Integrable (⇑(𝓕 (K f) : State)) :=
    (h₂.integrable_mul (Lp.memLp (𝓕 f : State))).congr (by
      filter_upwards [hk f] with ξ hξ using hξ.symm)
  have hinv := P1Quarter.inverse_rep (𝓕 (K f)) hi
  rw [fourierInv_fourier_eq] at hinv
  filter_upwards [hinv] with x hx
  rw [hx,modulation h₁ h₂ _ f (hk f),← Lp.inner_fourier_eq (u x)]
  exact congrArg (fun v => inner ℂ v (𝓕 f : State)) (F.apply_symm_apply _).symm

#print axioms modulation
#print axioms Free.read
end Helmholtz.P1S4Resolvent
end
