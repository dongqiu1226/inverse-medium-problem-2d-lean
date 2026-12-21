import ScMedia
import Helmholtz.P1S4Diagonalize
import Helmholtz.P1S4WaveCFC

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.P1S4Spectrum (Interval Symbol coordinate)

/-! Spectral measures and multiplicities need not be those of the
Fourier transform. A measurable map to the unit interval gives a
contractive unital star homomorphism on continuous symbols. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Φ : Coordinates μ}
    {a : Ω → ℂ} {A B : Op}

theorem mult_extensional (hA : Mult Φ a A) (hB : Mult Φ a B) : A = B := by
  apply ContinuousLinearMap.ext
  intro u
  apply Φ.injective
  apply Lp.ext
  filter_upwards [hA u,hB u] with ξ ha hb
  exact ha.trans hb.symm

namespace SpectralMap

variable {j : Ω → ↑Helmholtz.P1S4Spectrum.Interval} (onto : Function.Surjective Φ) (hj : Measurable j)

theorem exists_action (onto : Function.Surjective Φ) (hj : Measurable j) (f : Symbol) :
    ∃ T : Op, ‖T‖ ≤ ‖f‖ ∧ Mult Φ (fun ξ => f (j ξ)) T :=
  spectral_multiplier Φ onto (f.continuous.measurable.comp hj) (norm_nonneg _)
    (fun ξ => f.norm_coe_le_norm (j ξ))

def act (f : Symbol) : Op := (exists_action onto hj f).choose

theorem act_bound (f : Symbol) : ‖act onto hj f‖ ≤ ‖f‖ :=
  (exists_action onto hj f).choose_spec.1

theorem action (f : Symbol) : Mult Φ (fun ξ => f (j ξ)) (act onto hj f) :=
  (exists_action onto hj f).choose_spec.2

theorem plus (f g : Symbol) : act onto hj (f+g) = act onto hj f + act onto hj g := by
  apply mult_extensional (action _ _ _)
  intro u
  rw [add_apply,map_add]
  filter_upwards [action onto hj f u,action onto hj g u,
    Lp.coeFn_add (Φ (act onto hj f u)) (Φ (act onto hj g u))] with ξ h₁ h₂ h₃
  rw [h₃,Pi.add_apply,h₁,h₂,ContinuousMap.add_apply,add_mul]

theorem times (f g : Symbol) : act onto hj (f*g) = act onto hj f * act onto hj g := by
  apply mult_extensional (action _ _ _)
  intro u
  change ∀ᵐ ξ ∂μ, Φ (act onto hj f (act onto hj g u)) ξ = _
  filter_upwards [action onto hj f (act onto hj g u),action onto hj g u] with ξ h₁ h₂
  rw [h₁,h₂,ContinuousMap.mul_apply,mul_assoc]

theorem scalar (c : ℂ) : act onto hj (algebraMap ℂ Symbol c) = algebraMap ℂ Op c := by
  apply mult_extensional (action _ _ _)
  intro u
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,smul_apply]
  change ∀ᵐ ξ ∂μ, Φ (c • u) ξ = _
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (Φ u)] with ξ hξ
  rw [hξ,Pi.smul_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
    smul_eq_mul,smul_eq_mul,mul_one]

theorem conjugate (f : Symbol) : act onto hj (star f) = star (act onto hj f) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [star_eq_adjoint,adjoint_inner_left,
    ← Φ.inner_map_map (act onto hj (star f) u) v,
    ← Φ.inner_map_map u (act onto hj f v),L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [action onto hj (star f) u,action onto hj f v] with ξ h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply,RCLike.inner_apply,ContinuousMap.star_apply,
    map_mul,Complex.star_def,starRingEnd_self_apply]
  ring

def representation : Symbol →⋆ₐ[ℂ] Op where
  toFun := act onto hj
  map_add' := plus onto hj
  map_mul' := times onto hj
  map_zero' := by simpa only [map_zero] using scalar onto hj 0
  map_one' := by simpa only [map_one] using scalar onto hj 1
  commutes' := scalar onto hj
  map_star' := conjugate onto hj

theorem self : IsSelfAdjoint (act onto hj coordinate) := by
  have h : star coordinate = coordinate := by
    apply ContinuousMap.ext
    intro r
    simp [coordinate]
  exact (conjugate onto hj coordinate).symm.trans (congrArg (act onto hj) h)

theorem naturality (F : ℂ → ℂ) (hc : Continuous F) :
    Mult Φ (fun ξ => F (coordinate (j ξ))) (cfc F (act onto hj coordinate)) := by
  let φ := representation onto hj
  have h₁ : IsStarNormal coordinate := by infer_instance
  have h₂ : IsStarNormal (φ coordinate) := (self onto hj).isStarNormal
  have h₃ : Continuous φ := by
    refine (φ.toLinearMap.mkContinuous 1 ?_).continuous
    intro f
    rw [one_mul]
    exact act_bound onto hj f
  have hh : act onto hj (cfc F coordinate) = cfc F (act onto hj coordinate) :=
    φ.map_cfc F coordinate hc.continuousOn h₃ h₁ h₂
  rw [← hh]
  intro u
  filter_upwards [action onto hj (cfc F coordinate) u] with ξ hξ
  rw [hξ,Helmholtz.P1S4Spectrum.pointwise hc]

end SpectralMap

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
