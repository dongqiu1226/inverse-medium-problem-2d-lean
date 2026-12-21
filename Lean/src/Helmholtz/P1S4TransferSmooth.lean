import Helmholtz.P1S4CFCFourier
import Helmholtz.P1S4Interaction

/-! Lemma 4.4, C. A fixed smooth spectral multiplier only
costs the second moment of its Fourier transform. The smallness
hypothesis tests the resolvent difference along the free orbit,
without an operator norm comparison of the two media. -/
noncomputable section
open NormedSpace ContinuousLinearMap Helmholtz.Data Helmholtz.Interfaces
open MeasureTheory FourierTransform Set Filter
open scoped InnerProduct Real SchwartzMap
namespace Helmholtz.P1S4Evolution

def price (g : 𝓢(ℝ,ℂ)) :=
  ∫ τ : ℝ, ‖(𝓕 g) τ‖ * (1+‖2*π*τ‖)^2

theorem price_nonneg (g : 𝓢(ℝ,ℂ)) : 0 ≤ price g :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)

theorem moment (g : 𝓢(ℝ,ℂ)) :
    Integrable (fun τ : ℝ => ‖(𝓕 g) τ‖ * (1+‖2*π*τ‖)^2) := by
  let L := ‖2*π‖
  have h₁ := ((𝓕 g).integrable_pow_mul volume 1).const_mul (2*L)
  have h₂ := ((𝓕 g).integrable_pow_mul volume 2).const_mul (L^2)
  refine (((𝓕 g).integrable.norm.add h₁).add h₂).congr ?_
  filter_upwards with τ
  simp only [Pi.add_apply,norm_mul (2*π) τ,L]
  ring

set_option maxHeartbeats 850000 in
theorem comparison {A B : Op} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (u : State) (g : 𝓢(ℝ,ℂ))
    {D h : ℝ} (hd : 0 ≤ D) (hh : 0 ≤ h)
    (hdiff : ∀ t, ‖(B-A) (wave B t u)‖ ≤ D*h*(1+‖t‖)) :
    ‖smooth B g u - smooth A g u‖ ≤ price g * D * h := by
  have hi := moment g
  have hs : Integrable (fun τ : ℝ => (𝓕 g) τ • wave B (2*π*τ) - (𝓕 g) τ • wave A (2*π*τ)) :=
    (integrable_wave hb g).sub (integrable_wave ha g)
  let F := ContinuousLinearMap.apply ℂ State u
  change ‖F (smooth B g) - F (smooth A g)‖ ≤ _
  rw [← map_sub F,formula hb,formula ha,← integral_sub (integrable_wave hb g)
    (integrable_wave ha g),← F.integral_comp_comm hs]
  refine (norm_integral_le_integral_norm _).trans ?_
  unfold price
  rw [← integral_mul_const,← integral_mul_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((hi.mul_const _).mul_const _)
  filter_upwards with τ
  rw [← smul_sub,map_smul,map_sub,norm_smul]
  exact (mul_le_mul_of_nonneg_left (duhamel ha B u hd hh hdiff (2*π*τ)) (norm_nonneg _)).trans_eq
    (by ring)

#print axioms price_nonneg
#print axioms moment
#print axioms comparison
end Helmholtz.P1S4Evolution
end
