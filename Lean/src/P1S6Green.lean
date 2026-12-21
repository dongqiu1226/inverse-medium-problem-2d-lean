import P1S6FreePair
import Helmholtz.P1S6Volume
import Helmholtz.P1S6Readout

/-! Section 6, lines 2281–2295 and 2489–2508, C. From the free
integral formula and the local volume equation to the Green identity,
without assuming perturbed flux or differentiability of S. -/
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS
open FirstBorn FirstBorn.Radiation
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (p : C(Ω,ℂ)) (k : ℝ) (b : HilbertBasis ι ℂ (Waves arc))

set_option maxHeartbeats 2000000 in
theorem concrete_green (hk : 0 < k) (hd : DenseRange (embed μ)) {K : Ω → Ω → ℝ}
    (hint : Integrable (Function.uncurry K) (μ.prod μ)) (hsym : ∀ x y, K x y = K y x)
    {G M Q T : Waves μ →L[ℂ] Waves μ} (hg : Represents μ G (outgoing p k K))
    (hM : M† = M) (hQ : Q† = Q) {U : Set ℝ} (hU : IsOpen U) {a : ℝ} (ha : a ∈ U)
    (ht : ∀ y, T (y-G ((M+a • Q) y)) = y)
    {v : ℝ → Columns ι (Waves μ)} {S : ℝ → Waves arc →L[ℂ] Waves arc}
    (hv : ∀ t ∈ U, ∀ g, includeHS b (v t) g =
      incident μ p k g + G ((M+t • Q) (includeHS b (v t) g)))
    (hS : ∀ t ∈ U, ∀ g, (alpha k • ((S t - 1) g) : Waves arc) =ᵐ[arc]
      fun θ => amplitude k * ∫ x, conj (planePhase k (p x) θ) *
        ((M+t • Q) (includeHS b (v t) g)) x ∂μ) :
    DifferentiableAt ℝ v a ∧ DifferentiableAt ℝ S a ∧
    star (S a) * S a = 1 ∧ S a * star (S a) = 1 ∧
    star (S a) * deriv S a = ((k:ℂ)^2*gamma) •
      ((includeHS b (v a))† ∘L (Q ∘L includeHS b (v a))) ∧
    ∃ B : Columns ι (Waves arc), includeHS b B = star (S a) * deriv S a ∧
      ‖B‖ ≤ k^2 * (‖includeHS b (v a)‖ * (‖Q‖ * ‖v a‖)) := by
  obtain ⟨I,pair,left,right,hI,_,hp,hsharp,_,hl,hbound,hadj,law⟩ :=
    concrete_pair μ p k b hd hint hsym hg
  have h₁ (t : ℝ) (h : t ∈ U) : v t = I + left G ((left M+t • left Q) (v t)) := by
    refine volume_lift b left hl (G := G) (M := M) (Q := Q) (t := t) ?_
    intro g
    rw [hI]
    exact hv t h g
  have h₂ (t : ℝ) (h : t ∈ U) :
      S t = 1 + flux pair (includeHS b) k I ((left M+t • left Q) (v t)) := by
    refine source_identity μ p k b hk hI hp ?_
    intro g
    have he : includeHS b ((left M+t • left Q) (v t)) = (M+t • Q) ∘L includeHS b (v t) := by
      rw [← map_smul left,← map_add left,hl]
    rw [he]
    exact hS t h g
  have hi (w : Columns ι (Waves μ)) :
      left T (w - left G ((left M+a • left Q) w)) = w := by
    rw [← map_smul,← map_add]
    exact inverse_lift b left hl ht w
  have dv := (volume_deriv (left G) (left M) (left Q) I (left T) hU ha h₁ hi).differentiableAt
  have ds := response_diff pair (includeHS b) k I (left M) (left Q) h₂ hU ha dv
  have hu := isometry law (hadj M hM) (hadj Q hQ) h₁ h₂ a ha
  have hs : includeHS b ((k^2:ℝ) • pair I ((left M+a • left Q) (v a))) = S a - 1 := by
    rw [h₂ a ha]
    exact (add_sub_cancel_left _ _).symm
  have hgen := generator_identity law (hadj M hM) (hadj Q hQ) h₁ h₂ hU ha dv
  refine ⟨dv,ds,hu,onto b hu hs,?_,_,hgen,?_⟩
  · suffices hh : includeHS b ((k^2:ℝ) • pair (v a) (left Q (v a))) =
        ((k:ℂ)^2*gamma) • ((includeHS b (v a))† ∘L (Q ∘L includeHS b (v a))) from
      hgen.symm.trans hh
    rw [map_smul,hp,hl]
    have hc (u : Waves arc →L[ℂ] Waves arc) :
        ((k^2:ℝ):ℂ) • u = (k^2:ℝ) • u := Complex.coe_smul _ _
    rw [← hc,Complex.ofReal_pow,smul_smul]
  · rw [generator,norm_smul,Real.norm_of_nonneg (sq_nonneg k)]
    exact mul_le_mul_of_nonneg_left ((hsharp _ _).trans
      (mul_le_mul_of_nonneg_left (hbound Q _) (norm_nonneg _))) (sq_nonneg _)

#print axioms concrete_green
end Helmholtz.Instability.P1HS
