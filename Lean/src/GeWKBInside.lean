import GeWKBEikonal

/-!
Lemma 5.2, lines 1513–1527. Classification C.
The same local chart determines φ, a and the unmollified correction b.
The mollified correction c is passed to the Helmholtz operator.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo

def rayVelocity (φ : ScalarField) : Velocity := grad φ

theorem LocalC.toSmooth {f : ScalarField} {x : Plane} (h : LocalC f x) :
    SmoothField f x :=
  ⟨Filter.Eventually.mono h (fun _ ht ↦ ht.differentiableAt (by norm_num)),h.second⟩

theorem optical_residual {X : ChartMap} {j : Polar} {s θ r k : ℝ}
    {φ a b c n : ScalarField}
    (h : PolarAt X j s θ) (hj : 0 < j s θ)
    (hs : n (X s θ)*‖radial X s θ‖^2 = 1)
    (hφ : LocalC φ (X s θ)) (hp : Coincide (polarValue X φ) flat s θ)
    (ha : LocalC a (X s θ)) (hb : DifferentiableAt ℝ b (X s θ))
    (h₀ : Coincide (polarValue X a) (principal j) s θ)
    (h₁ : Coincide (polarValue X b) (secondary j r) s θ)
    (hf : InitialForcing j r s θ) (hc : LocalC c (X s θ)) (hk : 0 < k) :
    transfer (rayVelocity φ) (laplace φ (X s θ)) a (X s θ) = 0 ∧
    transfer (rayVelocity φ) (laplace φ (X s θ)) b (X s θ) = -laplace a (X s θ) ∧
    ‖negativeHelmholtz n k (ansatz φ a c k) (X s θ)‖ =
      ‖amplitudeError (rayVelocity φ) (laplace φ (X s θ)) k a c (X s θ)‖ := by
  obtain ⟨hy,hn⟩ := phase_gradient h hj hs hφ.toSmooth hp
  obtain ⟨ht,ht'⟩ := wkb_transfer (Y := rayVelocity φ) h hj hs hy hφ.toSmooth hp
    ha.toSmooth hb h₀ h₁ hf
  exact ⟨ht,ht',wkb_error_norm (Y := rayVelocity φ) hφ ha hc rfl hn ht hk⟩

#print axioms LocalC.toSmooth
#print axioms optical_residual
end Helmholtz.Paper.WKB
end
