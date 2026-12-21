import P1S6PhysicalOutgoing
import Helmholtz.P1S6TestBridge

/-! Section 6, lines 2281–2295, 2490–2583, C. Physical estimate on a dense test class. The domain and weak equation for every total field column are now consequences, as are the rapid compositions with the free outgoing inverse. -/
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Model P1Flow.Cutoff TestSpace
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (p : C(Ω,ℂ)) (b : HilbertBasis ι ℂ (Waves arc))

variable {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  (M : Model ℂ) (lee : LeeFlow (Phase ℂ)) (e : OrthonormalBasis (Fin 2) ℝ ℂ)
  (A : Op ℂ (Act (Waves μ))) (P D : CompOp ℂ (Act (Waves μ)))

include lee in
set_option maxHeartbeats 2400000 in
theorem physical_tests {τ : Type} (bg : M.Background)
    (hl : LeftEstimate e A P) (hr : RightEstimate e A D) (hz : ZeroEstimate A)
    (hd : DenseRange (embed μ)) (hp : Topology.IsClosedEmbedding p)
    (hm : Measure.map p μ = volume.restrict (Metric.closedBall (0:ℂ) 4))
    (hk : Realizes volume (density χ) K) (hc' : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest p K A) (hB : Hankel.Outgoing B) (hj : Normalized B)
    {C : ℝ} (hc : 1 ≤ C) (m : ℕ) :
    ∃ S₀ K₀ : ℝ, 1 ≤ S₀ ∧ 0 < K₀ ∧ ∃ Z : ℕ, ∀ x : Regime, S₀ ≤ x.N → x.h ≤ 1 →
    ∀ (S : ℝ → Act (Waves arc)) (G : ℝ → Act (Waves μ)) (Q L₀ : Act (Waves μ))
      (U : Columns ι (Waves μ)) (F cut : Act (Waves μ)) (j d : τ → Waves μ) (κ : C(Ω,ℂ)) (O : Set ℝ),
    supported p κ → (∀ f : C(Ω,ℂ), cut (embed μ f) = embed μ (κ*f)) →
    Integrable (Function.uncurry (radial p x.h B)) (μ.prod μ) →
    Represents μ F (radial p x.h B) → ‖F‖ ≤ C*x.h⁻¹ →
    includeHS b U = incident μ p x.h⁻¹ →
    L₀† = L₀ → Q† = Q → IsOpen O → (∀ u, |u| ≤ (x.N^3)⁻¹ → u ∈ O) →
    (∀ u ∈ O, ∀ y, G u y = F (y + (L₀+u • Q) (G u y))) →
    (∀ u ∈ O, ∀ y, y = F ((L₀+u • Q) y) → y = 0) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖G u‖ ≤ C*x.h⁻¹) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖L₀ + u • Q‖ ≤ C) → ‖Q‖ ≤ C →
    (∀ u ∈ O, ∀ g, (alpha x.h⁻¹ • ((S u - 1) g) : Waves arc) =ᵐ[arc]
      fun θ => amplitude x.h⁻¹ * ∫ z, conj (planePhase x.h⁻¹ (p z) θ) *
        ((L₀+u • Q) (includeHS b (columnTotal b G Q L₀ U u) g)) z ∂μ) →
    (x.N < x.h⁻¹ →
      Q = M.signal A x ∧
      (∀ u, |u| ≤ (x.N^3)⁻¹ → ∀ v, cut ((L₀ + u • Q) v) = (L₀ + u • Q) v) ∧
      DenseRange j ∧ Inverse j d F ∧
      (∀ u, ∀ hu : |u| ≤ (x.N^3)⁻¹, OnTests j d (L₀+u • Q) x.h (input M.p 0 (atParam x u hu))
        (cutOp K A) (cutLeft K P) (cutRight K D))) →
    ∃ f : ℝ → Columns ι (Waves arc),
      (∀ u ∈ O, DifferentiableAt ℝ S u ∧ star (S u) * S u = 1 ∧ S u * star (S u) = 1 ∧
        includeHS b (f u) = star (S u) * deriv S u) ∧
      ‖iteratedDeriv m f x.b‖ ≤ K₀*x.h⁻¹^(3/2:ℝ)*x.N^Z := by
  obtain ⟨S₀,K₀,hS₀,hK₀,Z,h⟩ := physical_outgoing μ p b M lee e A P D bg hl hr hz
    hd hp hm hk hc' hw hB hj hc m
  refine ⟨S₀,K₀,hS₀,hK₀,Z,?_⟩
  intro x hN ht S G Q L₀ U F cut j d κ O hκ hw' hi hf hfn hu hl₀ hq ho hs hfree hzero hres hL hq' hS hup
  refine h x hN ht S G Q L₀ U F cut κ O hκ hw' hi hf hfn hu hl₀ hq ho hs hfree hzero hres hL hq' hS ?_
  intro hx
  obtain ⟨he,hcut,hj',hd',hop⟩ := hup hx
  refine ⟨he,hcut,fun u hub => ?_⟩
  exact test_bridge b lee e bg hd hj' hd' hj hi hf hu hl₀ hq (hfree u (hs u hub)) hub
    (hop u hub) (depth m)

#print axioms physical_tests
end Helmholtz.Instability.P1HS

