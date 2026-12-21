import Helmholtz.P1S6EmissionTravel
import Helmholtz.P1S6EmissionIBP

/-! Lemma 6.3, lines 2513–2555. Class C. An exact Fourier identity for the momentum average. No distributional product occurs in the incoming rows because their momentum sections have compact support. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Emission
open Model Filter
open scoped Topology

open MeasureTheory Complex
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def plane (t : ℝ) (u ξ : E) := osc t (fun η => -inner ℝ u η) ξ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem plane_split (t : ℝ) (u η ξ : E) :
    plane t u ξ = plane t u η * plane t u (ξ-η) := by
  dsimp only [plane,osc]
  rw [← Complex.exp_add,inner_sub_right]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem plane_cont (t : ℝ) (u : E) : Continuous (plane t u) :=
  (osc_smooth ((contDiff_const.inner ℝ contDiff_id).neg) t).continuous

theorem translated_integrable {φ f : E → ℝ} (hφ : Continuous φ) (hφ' : Integrable φ)
    (hf : Continuous f) (hf' : Integrable f) (t : ℝ) :
    Integrable (fun p : E × E => φ p.1 * f (p.2 - t • p.1)) (volume.prod volume) := by
  have hc : Continuous (fun p : E × E => φ p.1 * f (p.2 - t • p.1)) := by fun_prop
  rw [integrable_prod_iff hc.aestronglyMeasurable]
  constructor
  · exact ae_of_all _ (fun y => (hf'.comp_sub_right (t • y)).const_mul (φ y))
  simp_rw [norm_mul,integral_const_mul]
  have h (y : E) : (∫ z, ‖f (z-t • y)‖) = ∫ z, ‖f z‖ :=
    integral_sub_right_eq_self (fun z => ‖f z‖) _
  simp_rw [h]
  exact hφ'.norm.mul_const _

theorem transform_average {φ f : E → ℝ} (hφ : Continuous φ) (hφ' : Integrable φ)
    (hf : Continuous f) (hf' : Integrable f) (t : ℝ) (u : E) :
    (∫ ξ, ((∫ η, φ η * f (ξ-t • η):ℝ):ℂ) * plane t u ξ) =
    (∫ η, (φ η:ℂ) * plane t u (t • η)) * (∫ ξ, (f ξ:ℂ) * plane t u ξ) := by
  let G (p : E × E) := ((φ p.1 * f (p.2-t • p.1):ℝ):ℂ) * plane t u p.2
  have hg : Integrable G (volume.prod volume) := by
    have h := translated_integrable hφ hφ' hf hf' t
    exact (h.ofReal (𝕜:=ℂ)).mul_bdd ((plane_cont t u).comp continuous_snd).aestronglyMeasurable
      (c:=1) (ae_of_all _ fun p => (osc_norm _ _ _).le)
  have hr (η : E) : (∫ ξ, G (η,ξ)) =
      (φ η:ℂ) * plane t u (t • η) * (∫ ξ, (f ξ:ℂ) * plane t u ξ) := by
    rw [← integral_sub_right_eq_self (fun ξ => (f ξ:ℂ) * plane t u ξ) (t • η),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [G,Complex.ofReal_mul]
    rw [plane_split t u (t • η) ξ]
    ring
  rw [← integral_mul_const]
  simp_rw [← hr]
  rw [integral_integral_swap hg]
  simp_rw [← integral_complex_ofReal,← integral_mul_const]
  rfl

#print axioms plane_split
#print axioms plane_cont
#print axioms translated_integrable
#print axioms transform_average
end Emission
end Helmholtz.Instability.P1Flow

