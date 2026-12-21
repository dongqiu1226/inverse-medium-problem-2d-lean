import Helmholtz.P1S6EmissionSource

/-! Lemma 6.3, lines 2513–2555. Class C. The free outgoing composition is rapidly decreasing in operator norm, including the adjoint. Self-adjointness is proved from reality of each compact incoming symbol. -/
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

variable [SecondCountableTopology Ω]
  {cut : Waves μ →L[ℂ] Waves μ}

def cost (μ : Measure Ω) [IsFiniteMeasure μ] := normCost μ * ((2*π)^2)⁻¹

set_option maxHeartbeats 650000 in
theorem op_bound {C : ℝ} (hc : 0 ≤ C)
    (hd : DenseRange (embed μ)) (hp : Topology.IsClosedEmbedding p)
    (hm : Measure.map p μ = volume.restrict (Metric.closedBall (0:E) 4))
    (hκ : supported p κ) (hcut : ∀ f : C(Ω,ℂ), cut (embed μ f) = embed μ (κ*f))
    (hs : Active a) (ha : Continuous a)
    (ht : 0 < t) (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hg : Continuous g) (hH : Away t H g)
    (hi : Integrable (Function.uncurry (scaledFree p t H)) (μ.prod μ))
    (hF : Represents μ F (scaledFree p t H))
    (hA : Represents μ A (fun x y => weylKernel t (K t a) (p x) (p y)))
    (h : ∀ x z, ‖z‖ ≤ 1 → ‖packet (shield χ) t a g x z‖ ≤ C) :
    A† = A ∧ ‖A ∘L (F ∘L cut)‖ ≤ cost μ * C := by
  have hp' : Continuous (fun u : Ω × Ω => (p u.1,p u.2)) :=
    (hp.continuous.comp continuous_fst).prodMk (hp.continuous.comp continuous_snd)
  have hT : Continuous (fun u : Ω × Ω => weylKernel t (K t a) (p u.1) (p u.2)) :=
    (weyl_cont hs ha ht hk).comp hp'
  constructor
  · exact kernel_selfadjoint (K:=fun x y => weylKernel t (K t a) (p x) (p y)) hd
      (hT.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
      (fun x y => weyl_symmetry t (K t a) (p x) (p y)) hA
  let T := (⟨_,hT⟩ : C(Ω × Ω,ℂ)).curry
  have h' := cut_bound hc hp.measurableEmbedding hm hκ hs ha ht hk hr hg hH h
  rw [cost,mul_assoc]
  exact composition_bound (T:=T) hd hA (right_integrable hi κ)
    (right_represents hF hcut) (by positivity) h'

theorem op_sequence {a : ℕ → E × E → ℝ} {g : ℕ → E → ℂ} {t : ℕ → ℝ}
    (hd : DenseRange (embed μ)) (hp : Topology.IsClosedEmbedding p)
    (hm : Measure.map p μ = volume.restrict (Metric.closedBall (0:E) 4))
    (ha : Uniform a) (hs : ∀ i, Active (a i)) (hg : Uniform g)
    (ht : ∀ i, 0 < t i) (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (r : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i (H : E → ℂ) (κ : C(Ω,ℂ))
      (A F cut : Waves μ →L[ℂ] Waves μ),
      supported p κ → (∀ f : C(Ω,ℂ), cut (embed μ f) = embed μ (κ*f)) →
      Away (t i) H (g i) →
      Integrable (Function.uncurry (scaledFree p (t i) H)) (μ.prod μ) →
      Represents μ F (scaledFree p (t i) H) →
      Represents μ A (fun x y => weylKernel (t i) (K (t i) (a i)) (p x) (p y)) →
      A† = A ∧ ‖A ∘L (F ∘L cut)‖ ≤ D*t i^r := by
  obtain ⟨C,hC,h⟩ := packet_uniform ha hs hg (shield_cont χ) (shield_compact χ hr)
    (shield_radius χ hr) ht r
  refine ⟨cost μ*C,by unfold cost normCost;positivity,?_⟩
  intro i H κ A F cut hκ hcut hH hi hF hA
  rw [mul_assoc]
  exact op_bound (mul_nonneg hC (pow_pos (ht i) r).le) hd hp hm hκ hcut (hs i)
    (ha.1 i).continuous (ht i) hk hr (hg.1 i).continuous hH hi hF hA (h i)

#print axioms op_bound
#print axioms op_sequence
end Helmholtz.Instability.P1HS

