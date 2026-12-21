import Helmholtz.P1S6EmissionProduct
import Helmholtz.P1S6EmissionDisk

/-! Lemma 6.3, lines 2513–2555. Class C. An explicit radial or nonradial source cutoff and the corresponding scalar product kernel. The uncut kernel need only be integrable on the square. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A F : Waves μ →L[ℂ] Waves μ} {T : Kernel Ω} {B : Ω → Ω → ℂ}

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model
open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : Ω → E} {t : ℝ} {χ : ContDiffBump (0:E)}
  {K : Mask E} {a : E × E → ℝ} {H g : E → ℂ} {κ : C(Ω,ℂ)}

def scaledFree (p : Ω → E) (t : ℝ) (H : E → ℂ) (y z : Ω) :=
  (t^2:ℝ)⁻¹ • H (p y-p z)

def supported (p : Ω → E) (κ : C(Ω,ℂ)) :=
  (∀ z, ‖κ z‖ ≤ 1) ∧ (∀ z, κ z ≠ 0 → ‖p z‖ ≤ 1)

omit [IsFiniteMeasure μ] in
theorem right_integrable (hB : Integrable (Function.uncurry B) (μ.prod μ))
    (κ : C(Ω,ℂ)) :
    Integrable (Function.uncurry (fun x y => B x y * κ y)) (μ.prod μ) := by
  have h : AEStronglyMeasurable (fun p : Ω × Ω => κ p.2) (μ.prod μ) :=
    κ.continuous.aestronglyMeasurable.comp_snd
  exact hB.mul_bdd h (ae_of_all _ fun p => κ.norm_coe_le_norm p.2)

theorem right_represents (hF : Represents μ F B)
    (hκ : ∀ f : C(Ω,ℂ), A (embed μ f) = embed μ (κ*f)) :
    Represents μ (F ∘L A) (fun x y => B x y * κ y) := by
  intro f
  rw [comp_apply,hκ]
  simpa only [ContinuousMap.mul_apply,mul_assoc] using hF (κ*f)

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure μ] in
theorem cut_bound {C : ℝ} (hc : 0 ≤ C)
    (hp : MeasurableEmbedding p) (hm : Measure.map p μ = volume.restrict (Metric.closedBall (0:E) 4))
    (hκ : supported p κ) (hs : Active a) (ha : Continuous a)
    (ht : 0 < t) (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hg : Continuous g) (hH : Away t H g)
    (h : ∀ x z, ‖z‖ ≤ 1 → ‖packet (shield χ) t a g x z‖ ≤ C) (x z : Ω) :
    ‖∫ y, weylKernel t (K t a) (p x) (p y) * (scaledFree p t H y z * κ z) ∂μ‖ ≤
      ((2*π)^2)⁻¹*C := by
  by_cases hz : κ z = 0
  · simp only [hz,mul_zero,integral_zero,norm_zero]
    positivity
  simp_rw [scaledFree,← mul_assoc,integral_mul_const]
  rw [disk_compose hp hm hs ha ht hk hr hg hH (p x) (p z) (hκ.2 z hz),norm_mul,
    norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((2*π:ℝ)^2)⁻¹)]
  exact (mul_le_of_le_one_right (by positivity) (hκ.1 z)).trans
    (mul_le_mul_of_nonneg_left (h _ _ (hκ.2 z hz)) (by positivity))

#print axioms right_integrable
#print axioms right_represents
#print axioms cut_bound
end Helmholtz.Instability.P1HS

