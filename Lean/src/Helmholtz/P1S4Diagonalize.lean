import Helmholtz.P1S4StarAction

/-! Lemma 4.4, C. Pass the Fourier action through continuous
functional calculus using two star algebra homomorphisms, the
spectral representation and evaluation at one point. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.P1S4Spectrum

def coordinate : Symbol := ⟨fun r => ((r:ℝ):ℂ),
  Complex.continuous_ofReal.comp continuous_subtype_val⟩

theorem pointwise {F : ℂ → ℂ} (hf : Continuous F) (r : Interval) :
    cfc F coordinate r = F (coordinate r) := by
  let φ : Symbol →⋆ₐ[ℂ] ℂ := ContinuousMap.evalStarAlgHom ℂ ℂ r
  have h₁ : IsStarNormal coordinate := by infer_instance
  have h₂ : IsStarNormal (φ coordinate) := by infer_instance
  have h₃ : Continuous φ := continuous_eval_const r
  exact (φ.map_cfc F coordinate hf.continuousOn h₃ h₁ h₂).trans
    (cfc_algebraMap (A:=ℂ) (φ coordinate) F)

theorem diagonalize {j : Index} {A : Op} (ha : Acts j coordinate A)
    (hs : IsSelfAdjoint A) {F : ℂ → ℂ} (hf : Continuous F) (u : State) :
    ∀ᵐ ξ ∂volume, (𝓕 (cfc F A u) : State) ξ = F (coordinate (j ξ))*(𝓕 u : State) ξ := by
  let φ := representation j
  have he : φ coordinate = A := (acts j coordinate).unique ha
  have h₁ : IsStarNormal coordinate := by infer_instance
  have h₂ : IsStarNormal (φ coordinate) := by rw [he]; exact hs.isStarNormal
  have h₃ : Continuous φ := by
    refine (φ.toLinearMap.mkContinuous 1 ?_).continuous
    intro f
    rw [one_mul]
    apply opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [← Lp.norm_fourier_eq,← Lp.norm_fourier_eq v]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [acts j f v] with ξ hξ
    change ‖(𝓕 (action j f v) : State) ξ‖ ≤ _
    rw [hξ,norm_mul]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)
  have h₄ := φ.map_cfc F coordinate hf.continuousOn h₃ h₁ h₂
  rw [he] at h₄
  rw [← h₄]
  filter_upwards [acts j (cfc F coordinate) u] with ξ hξ
  exact hξ.trans (by rw [pointwise hf])

#print axioms pointwise
#print axioms diagonalize
end Helmholtz.P1S4Spectrum
end
