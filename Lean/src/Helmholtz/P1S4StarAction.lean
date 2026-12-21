import Helmholtz.P1S4Spectrum

/-! Lemma 4.4, C. The spectral Fourier action is a unital
star algebra homomorphism. In particular a complex phase cannot
be silently replaced by its conjugate in this representation. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.P1S4Spectrum

variable (j : Index)

theorem action_add (f g : Symbol) : action j (f+g) = action j f + action j g := by
  apply (acts _ _).unique
  intro u
  rw [add_apply,FourierTransform.fourier_add]
  filter_upwards [acts j f u,acts j g u,
    Lp.coeFn_add (𝓕 (action j f u) : State) (𝓕 (action j g u))] with ξ h₁ h₂ h₃
  rw [h₃,Pi.add_apply,h₁,h₂,ContinuousMap.add_apply,add_mul]

theorem action_mul (f g : Symbol) : action j (f*g) = action j f * action j g := by
  apply (acts _ _).unique
  intro u
  change ∀ᵐ ξ ∂volume, (𝓕 (action j f (action j g u)) : State) ξ = _
  filter_upwards [acts j f (action j g u),acts j g u] with ξ h₁ h₂
  rw [h₁,h₂,ContinuousMap.mul_apply,mul_assoc]

theorem action_scalar (c : ℂ) :
    action j (algebraMap ℂ Symbol c) = algebraMap ℂ Op c := by
  apply (acts _ _).unique
  intro u
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,smul_apply]
  change ∀ᵐ ξ ∂volume, (𝓕 (c • u) : State) ξ = _
  rw [FourierTransform.fourier_smul]
  filter_upwards [Lp.coeFn_smul c (𝓕 u : State)] with ξ hξ
  rw [hξ,Pi.smul_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
    smul_eq_mul,smul_eq_mul,mul_one]

theorem action_star (f : Symbol) : action j (star f) = star (action j f) := by
  ext u : 1
  apply ext_inner_right ℂ
  intro v
  rw [star_eq_adjoint,adjoint_inner_left,← Lp.inner_fourier_eq,
    ← Lp.inner_fourier_eq u,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [acts j (star f) u,acts j f v] with ξ h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply,RCLike.inner_apply,ContinuousMap.star_apply,
    map_mul,Complex.star_def,starRingEnd_self_apply]
  ring

def representation : Symbol →⋆ₐ[ℂ] Op where
  toFun := action j
  map_add' := action_add j
  map_mul' := action_mul j
  map_zero' := by simpa only [map_zero] using action_scalar j 0
  map_one' := by simpa only [map_one] using action_scalar j 1
  commutes' := action_scalar j
  map_star' := action_star j

#print axioms action_add
#print axioms action_mul
#print axioms action_scalar
#print axioms action_star
end Helmholtz.P1S4Spectrum
end
