import GeWKBFan

/-!
Lemma 5.2, lines 1504–1514 and 1526. Classification C.
Bridge a local polar representation to the Cartesian collar condition
used by the free field comparison. Coordinate values may depend on z.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {n φ a b c : ScalarField} {X : ChartMap} {x y : Plane} {T s r k θ : ℝ}

def RealizedAt (n φ a b : ScalarField) (X : ChartMap) (r : ℝ) (z : Plane)
    (s θ : ℝ) :=
  X s θ = z ∧ φ z = s ∧ a z = principal (angularDensity n X) s θ ∧
    b z = secondary (angularDensity n X) r s θ

theorem Fan.free_equality (h : Fan n X y T) (hn : FlatOutside n)
    (hr : 0 < r) (hs : s ∈ Ico r T) (hd : 1+s < ‖y‖)
    (hp : RealizedAt n φ a b X r x s θ) :
    φ x = ‖x-y‖ ∧ a x = flatPrincipal ‖x-y‖ ∧ b x = flatSecondary ‖x-y‖ := by
  have hc := h.collar hn ⟨hr.trans_le hs.1,hs.2⟩ hd θ
  have hz : OnCone n X y s θ := Filter.Eventually.self_of_nhds (x := (s,θ)) (p := fun z : ℝ × ℝ => OnCone n X y z.1 z.2) hc
  have hh : ‖x-y‖ = s := by rw [← hp.1]; exact flat_radius hz (hr.trans_le hs.1)
  obtain ⟨h₁,h₂⟩ := h.coefficients hn hr hs hd θ
  rw [hh]
  exact ⟨hp.2.1,hp.2.2.1.trans h₁,hp.2.2.2.trans h₂⟩

theorem Fan.free_match (h : Fan n X y T) (hn : FlatOutside n) (hr : 0 < r)
    (hw : ∀ᶠ z in 𝓝 x, ∃ s θ, s ∈ Ico r T ∧ 1+s < ‖y‖ ∧ RealizedAt n φ a b X r z s θ) :
    flatMatch φ a b x y := by
  filter_upwards [hw] with z hz
  obtain ⟨t,u,ht,hd,hp⟩ := hz
  exact h.free_equality hn hr ht hd hp

theorem Fan.equations (h : Fan n X y T) (hn : FlatOutside n)
    (hr : r ∈ Ioc (0:ℝ) s) (hs : s < T) (hd : 1+r < ‖y‖)
    (hf : ∀ t ∈ Icc r s, angular X t θ ≠ 0)
    (hφ : LocalC φ (X s θ)) (hp : Coincide (polarValue X φ) flat s θ)
    (ha : LocalC a (X s θ)) (hb : DifferentiableAt ℝ b (X s θ))
    (h₀ : Coincide (polarValue X a) (principal (angularDensity n X)) s θ)
    (h₁ : Coincide (polarValue X b) (secondary (angularDensity n X) r) s θ)
    (hi : InitialForcing (angularDensity n X) r s θ) (hc : LocalC c (X s θ)) (hk : 0 < k) :
    transfer (rayVelocity φ) (laplace φ (X s θ)) a (X s θ) = 0 ∧
    transfer (rayVelocity φ) (laplace φ (X s θ)) b (X s θ) = -laplace a (X s θ) ∧
    ‖negativeHelmholtz n k (ansatz φ a c k) (X s θ)‖ =
      ‖amplitudeError (rayVelocity φ) (laplace φ (X s θ)) k a c (X s θ)‖ := by
  have hw := h.window ⟨hr.1.trans_le hr.2,hs⟩ θ
  exact optical_residual hw.chart (h.positive hn hr hs hd hf) hw.speed hφ hp ha hb h₀ h₁ hi hc hk

#print axioms Fan.free_equality
#print axioms Fan.free_match
#print axioms Fan.equations
end Helmholtz.Paper.WKB
end
