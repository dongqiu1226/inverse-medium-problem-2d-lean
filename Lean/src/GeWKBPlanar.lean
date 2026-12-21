import GeWKBPullback

/-!
Lemma 5.2, lines 1504–1527. Classification C.
Both amplitudes are defined by the same rays. The second transport
holds for the original correction, the residual for its regularization.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo.Ge (NearC axis)

variable {n c : ScalarField} {X : ChartMap} {Q : Back} {y : Plane}
  {r T s θ k : ℝ}

theorem Fan.planar (h : Fan n X y T) (hn : FlatOutside n)
    (hr : r ∈ Ioc (0:ℝ) s) (hs : s < T) (hd : 1+r < ‖y‖)
    (hf : ∀ t ∈ Icc r s, angular X t θ ≠ 0)
    (hX : ∀ t ∈ Icc r s, ChartC 4 X t θ)
    (hN : ∀ t ∈ Icc r s, NearC 3 n (X t θ))
    (hq : BackChart X Q s θ) (hc : LocalC c (X s θ)) (hk : 0 < k) :
    let x := X s θ
    let φ := polarTime Q
    let a := pullPolar Q (principal (angularDensity n X))
    let b := pullPolar Q (secondary (angularDensity n X) r)
    let Y := rayVelocity φ
    Y x = n x • radial X s θ ∧ ‖Y x‖^2 = n x ∧
    NearC 3 a x ∧ NearC 1 b x ∧ 0 < a x ∧
    transfer Y (laplace φ x) a x = 0 ∧
    transfer Y (laplace φ x) b x = -laplace a x ∧
    ‖negativeHelmholtz n k (ansatz φ a c k) x‖ =
      ‖amplitudeError Y (laplace φ x) k a c x‖ := by
  obtain ⟨ha,hb,hpos⟩ := h.pulled_amplitudes hn hr hs hd hf hX hN hq
  have hi := (h.regular hn hr hs hd hf hX hN).2.2
  have hp : LocalC (polarTime Q) (X s θ) := hq.time.mono (n := 2) (by decide)
  have ht := h.window ⟨hr.1.trans_le hr.2,hs⟩ θ
  have hy := phase_gradient ht.chart (h.positive hn hr hs hd hf)
    ht.speed hp.toSmooth (hq.trace flat)
  exact ⟨hy.1,hy.2,ha,hb,hpos,h.equations hn hr hs hd hf hp (hq.trace flat)
    (ha.mono (n := 2) (by decide)) (hb.diff le_rfl) (hq.trace _) (hq.trace _) hi hc hk⟩

#print axioms Fan.planar
end Helmholtz.Paper.WKB
end
