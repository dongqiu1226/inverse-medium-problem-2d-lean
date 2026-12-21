import P1S6PhysicalGenerator
import Helmholtz.P1S6EmissionSignal
import Helmholtz.P1S6HankelKernel
import Helmholtz.P1S6EmissionRapid

/-! Section 6, lines 2281–2295, 2490–2583, C. The physical two-dimensional estimate without either rapid composition hypothesis. A single classical outgoing profile is used throughout. Uncut Weyl estimates suffice. -/
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Model P1Flow.Cutoff
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (p : C(Ω,ℂ)) (b : HilbertBasis ι ℂ (Waves arc))

variable {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  (M : Model ℂ) (lee : LeeFlow (Phase ℂ)) (e : OrthonormalBasis (Fin 2) ℝ ℂ)
  (A : Op ℂ (Act (Waves μ))) (P D : CompOp ℂ (Act (Waves μ)))

set_option maxHeartbeats 2400000 in
theorem physical_outgoing (bg : M.Background)
    (hl : LeftEstimate e A P) (hr : RightEstimate e A D) (hz : ZeroEstimate A)
    (hd : DenseRange (embed μ)) (hp : Topology.IsClosedEmbedding p)
    (hm : Measure.map p μ = volume.restrict (Metric.closedBall (0:ℂ) 4))
    (hk : Realizes volume (density χ) K) (hc' : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest p K A) (hB : Hankel.Outgoing B) (hj : Normalized B)
    {C : ℝ} (hc : 1 ≤ C) (m : ℕ) :
    ∃ S₀ K₀ : ℝ, 1 ≤ S₀ ∧ 0 < K₀ ∧ ∃ Z : ℕ, ∀ x : Regime, S₀ ≤ x.N → x.h ≤ 1 →
    ∀ (S : ℝ → Act (Waves arc)) (G : ℝ → Act (Waves μ)) (Q L₀ : Act (Waves μ))
      (U : Columns ι (Waves μ)) (F cut : Act (Waves μ)) (κ : C(Ω,ℂ)) (O : Set ℝ),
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
      (∀ u, ∀ hu : |u| ≤ (x.N^3)⁻¹, scalarDomain M lee e (cutOp K A) (cutLeft K P) (cutRight K D)
        (atParam x u hu) (depth m) (columnTotal b G Q L₀ U u))) →
    ∃ f : ℝ → Columns ι (Waves arc),
      (∀ u ∈ O, DifferentiableAt ℝ S u ∧ star (S u) * S u = 1 ∧ S u * star (S u) = 1 ∧
        includeHS b (f u) = star (S u) * deriv S u) ∧
      ‖iteratedDeriv m f x.b‖ ≤ K₀*x.h⁻¹^(3/2:ℝ)*x.N^Z := by
  have hK := mask_rapid_cutoff hk
  obtain ⟨S₁,D₀,hS₁,hD₀,L,hrp⟩ := free_decay M lee e A bg hd hp hm hk hc' hw hB (depth m) (depth m)
  obtain ⟨S₂,K₀,hS₂,hK₀,Z,h⟩ :=
    physical_estimate μ p b M lee e (cutOp K A) (cutLeft K P) (cutRight K D)
      bg (cut_left hz hK hl) (cut_right hz hK hr) (cut_zero hz hK) hc hD₀ m L
  refine ⟨max S₁ S₂,K₀,hS₁.trans (le_max_left _ _),hK₀,Z,?_⟩
  intro x hN ht S G Q L₀ U F cut κ O hκ hw' hi hf hfn hu hl₀ hq ho hs hfree hzero hres hL hq' hS hup
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hN
  have hh := hf
  rw [radial_eq p x.h B x.hp hj] at hh
  refine h x h₂ ht S G Q L₀ U F cut (radialReal p x.h B) O hd
    (radial_integrable p x.h B hi) (radial_symmetry p x.h B) hh hfn hu hl₀ hq ho hs
    hfree hzero hres hL hq' hS ?_
  intro hx
  obtain ⟨he,hcut,hdom⟩ := hup hx
  refine ⟨he.trans (M.signal_cut (density_ok χ) hk A x).symm,hcut,hdom,?_⟩
  intro u hub
  exact hrp (atParam x u hub) h₁ ht F cut κ hκ hw' hi hf

#print axioms physical_outgoing
end Helmholtz.Instability.P1HS

