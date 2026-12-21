import Helmholtz.P1S4Multiplier

/-! Lemma 4.2, lines 895–898, C. The free resolvent of
C minus h² times the Laplacian is a genuine Fourier multiplier.
All frequencies here use cycles per unit length. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces
open scoped InnerProduct Real
namespace Helmholtz.P1S4Resolvent

def energy (h : ℝ) (ξ : Plane) := (2*π*h)^2 * ‖ξ‖^2
def symbol (C h : ℝ) (ξ : Plane) := (C + energy h ξ)⁻¹

def Free (C h : ℝ) (K : Op) : Prop :=
  ∀ f : State, ∀ᵐ ξ ∂volume,
    (𝓕 (K f) : State) ξ = (symbol C h ξ:ℂ)*(𝓕 f : State) ξ

variable {h C : ℝ} {K : Op}

theorem symbol_bound (h : ℝ) (hC : 0 < C) (ξ : Plane) :
    |symbol C h ξ| ≤ C⁻¹ := by
  have h₁ : 0 ≤ energy h ξ := by unfold energy; positivity
  rw [symbol,abs_of_nonneg (by positivity)]
  exact (inv_le_inv₀ (by positivity) hC).mpr (le_add_of_nonneg_right h₁)

theorem free (h : ℝ) (hC : 0 < C) :
    ∃ K : Op, Free C h K ∧ ‖K‖ ≤ C⁻¹ ∧ K† = K := by
  obtain ⟨T,hm,ht⟩ := multiplier (show Measurable (symbol C h) by
    unfold symbol energy; fun_prop) (by positivity) (symbol_bound h hC)
  let F := Lp.fourierTransformₗᵢ Plane ℂ
  let K : Op := F.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    F.toContinuousLinearEquiv.toContinuousLinearMap
  have he (f : State) : 𝓕 (K f) = T (𝓕 f) := F.apply_symm_apply _
  refine ⟨K,fun f => ?_,opNorm_le_bound _ (by positivity) ?_,?_⟩
  · rw [he]
    exact hm (𝓕 f)
  · intro f
    rw [← Lp.norm_fourier_eq,he,← Lp.norm_fourier_eq f]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  · ext f : 1
    apply ext_inner_right ℂ
    intro g
    rw [adjoint_inner_left,← Lp.inner_fourier_eq f,← Lp.inner_fourier_eq (K f),he,he,hm.inner]

theorem Free.eq {f w : State} (hk : Free C h K) (hc : 0 < C) :
    K f = w ↔ ∀ᵐ ξ ∂volume,
      ((C + energy h ξ:ℝ):ℂ) * (𝓕 w : State) ξ = (𝓕 f : State) ξ := by
  have hn (ξ : Plane) : ((C + energy h ξ:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show (C + energy h ξ) ≠ 0 by unfold energy; positivity)
  constructor
  · rintro rfl
    filter_upwards [hk f] with ξ hξ
    rw [hξ,symbol,Complex.ofReal_inv,mul_inv_cancel_left₀ (hn ξ)]
  intro he
  apply (Lp.fourierTransformₗᵢ Plane ℂ).injective
  change (𝓕 (K f):State) = 𝓕 w
  apply Lp.ext
  filter_upwards [hk f,he] with ξ hξ hξ'
  exact hξ.trans (by rw [← hξ',symbol,Complex.ofReal_inv,inv_mul_cancel_left₀ (hn ξ)])

#print axioms symbol_bound
#print axioms free
#print axioms Free.eq
end Helmholtz.P1S4Resolvent
end
