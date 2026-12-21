import Helmholtz.P1S6Readout

/-! Lemma 6.3, lines 2513–2555. Class C. Stationary scattering matrix for the volume equation and its exact physical far-field normalization. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A F : Waves μ →L[ℂ] Waves μ} {T : Kernel Ω} {B : Ω → Ω → ℂ}

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable (μ) (p : C(Ω,ℂ)) (k : ℝ) (L G : Waves μ →L[ℂ] Waves μ)

def stationary : Waves arc →L[ℂ] Waves arc :=
  1 + ((k:ℂ)^2 * gamma) • ((incident μ p k)† ∘L (L ∘L
    ((incident μ p k) + G ∘L (L ∘L incident μ p k))))

theorem stationary_ae (hk : 0 < k) (g : Waves arc) :
    (alpha k • ((stationary μ p k L G - 1) g) : Waves arc) =ᵐ[arc]
      fun θ => amplitude k * ∫ z, conj (planePhase k (p z) θ) *
        (L (incident μ p k g + G (L (incident μ p k g)))) z ∂μ := by
  let v := L (incident μ p k g + G (L (incident μ p k g)))
  let w := ((incident μ p k)†) v
  rw [stationary,add_sub_cancel_left,smul_apply,smul_smul,alpha_amplitude hk]
  change (amplitude k • w : Waves arc) =ᵐ[arc] _
  filter_upwards [Lp.coeFn_smul (amplitude k) w,incident_adjoint μ p k v] with t ht he
  exact ht.trans (congrArg (fun c => amplitude k * c) he)

#print axioms stationary
#print axioms stationary_ae
end Helmholtz.Instability.P1HS

