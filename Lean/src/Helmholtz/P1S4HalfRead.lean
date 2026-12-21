import Helmholtz.P1S4HalfPacket
import Helmholtz.P1S4ReadModel

/-! Lemmas 4.2 and 4.4, C. A quantitative continuous row
representative for the free resolvent on arbitrary L² inputs. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces
open scoped Real ComplexConjugate
namespace Helmholtz.P1S4Resolvent

variable {h C : ℝ} {K : Op}

def Modulus (u : Plane → State) (h A : ℝ) :=
  ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ x y, dist x y ≤ h*r^2 → ‖u x-u y‖ ≤ A*r/h

theorem Free.read_modulus (hk : Free C h K) (hc : 0 < C) (hh : 0 < h) :
    ∃ u, Read K u (area C / h) ∧ Modulus u h (halfCost C) := by
  have h₁ := weight_cont h hc
  have h₂ := weight_mem hc hh
  let F := Lp.fourierTransformₗᵢ Plane ℂ
  let u := fun x => F.symm (packet h₁ h₂ x)
  refine ⟨u,⟨F.symm.continuous.comp (packet_cont h₁ h₂),?_,?_⟩,?_⟩
  · intro x
    rw [show u x = F.symm (packet h₁ h₂ x) from rfl,F.symm.norm_map]
    exact (norm_packet h₁ h₂ x).trans_eq (norm_weight hc hh)
  · intro f
    have hi : Integrable (⇑(𝓕 (K f) : State)) :=
      (h₂.integrable_mul (Lp.memLp (𝓕 f : State))).congr (by
        filter_upwards [hk f] with ξ hξ using hξ.symm)
    have hinv := P1Quarter.inverse_rep (𝓕 (K f)) hi
    rw [fourierInv_fourier_eq] at hinv
    filter_upwards [hinv] with x hx
    rw [hx,modulation h₁ h₂ _ f (hk f),← Lp.inner_fourier_eq (u x)]
    exact congrArg (fun v => inner ℂ v (𝓕 f : State)) (F.apply_symm_apply _).symm
  intro r hr _ x y hx
  unfold u
  rw [← map_sub,F.symm.norm_map]
  exact half_packet hc hh hr hx

#print axioms Free.read_modulus
end Helmholtz.P1S4Resolvent
end
