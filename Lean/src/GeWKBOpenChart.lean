import GeWKBLocalInverse

/-!
Lemma 5.2, lines 1499–1527. Classification C.
Start from the optical fan, source clearance and a nonconjugate segment.
The local inverse, transport solutions and pointwise residual are outputs.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo.Ge (NearC axis)

variable {n : ScalarField} {X : ChartMap} {y : Plane} {r s θ T : ℝ}

theorem Fan.local_construction (h : Fan n X y T) (hn : FlatOutside n)
    (hr : r ∈ Ioc (0:ℝ) s) (hs : s < T) (hd : 1+r < ‖y‖)
    (hf : ∀ t ∈ Icc r s, angular X t θ ≠ 0)
    (hX : ∀ t ∈ Icc r s, ChartC 4 X t θ)
    (hN : ∀ t ∈ Icc r s, NearC 3 n (X t θ)) :
    let x := X s θ
    ∃ Q : Back, BackChart X Q s θ ∧
      (∀ᶠ z in 𝓝 x, X (Q z).1 (Q z).2 = z) ∧
      let φ := polarTime Q
      let a := pullPolar Q (principal (angularDensity n X))
      let b := pullPolar Q (secondary (angularDensity n X) r)
      let Y := rayVelocity φ
      NearC 4 φ x ∧ Y x = n x • radial X s θ ∧ ‖Y x‖^2 = n x ∧
      NearC 3 a x ∧ NearC 1 b x ∧ 0 < a x ∧
      transfer Y (laplace φ x) a x = 0 ∧
      transfer Y (laplace φ x) b x = -laplace a x ∧
      ∀ c : ScalarField, LocalC c x → ∀ k : ℝ, 0 < k →
        ‖negativeHelmholtz n k (ansatz φ a c k) x‖ =
          ‖amplitudeError Y (laplace φ x) k a c x‖ := by
  have ht := h.window ⟨hr.1.trans_le hr.2,hs⟩ θ
  have hm : s ∈ Icc r s := ⟨hr.2,le_rfl⟩
  obtain ⟨Q,hq,hv⟩ := ht.inverse (hf s hm) (hX s hm)
  have hzero : LocalC (fun _ ↦ (0:ℝ)) (X s θ) :=
    Filter.Eventually.of_forall fun _ ↦ contDiffAt_const
  obtain ⟨hy,he,ha,hb,hp,h₀,h₁,_⟩ :=
    h.planar hn hr hs hd hf hX hN hq hzero zero_lt_one
  refine ⟨Q,hq,hv,hq.time,hy,he,ha,hb,hp,h₀,h₁,?_⟩
  intro c hc k hk
  exact (h.planar hn hr hs hd hf hX hN hq hc hk).2.2.2.2.2.2.2

#print axioms Fan.local_construction
end Helmholtz.Paper.WKB
end
