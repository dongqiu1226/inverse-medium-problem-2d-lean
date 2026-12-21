import GeWKBTrace

/-!
Lemma 5.2, line 1513. Classification C.
The polar identities are local identities on a neighborhood. The
distance is the radial parameter there. No extension across the
source is imposed.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

def Coincide (a b : Polar) (s θ : ℝ) :=
  Function.uncurry a =ᶠ[𝓝 (s,θ)] Function.uncurry b

variable {a b j : Polar} {s θ : ℝ}

theorem Coincide.point (h : Coincide a b s θ) : a s θ = b s θ := by
  have he : ∀ᶠ p in 𝓝 (s,θ), a p.1 p.2 = b p.1 p.2 := h
  exact he.self_of_nhds

theorem Coincide.radial_eq (h : Coincide a b s θ) : radial a s θ = radial b s θ := by
  have he : (fun t ↦ a t θ) =ᶠ[𝓝 s] (fun t ↦ b t θ) :=
    (show ContinuousAt (fun t ↦ (t,θ)) s by fun_prop).tendsto.eventually h
  exact he.deriv_eq

theorem Coincide.angular_eq (h : Coincide a b s θ) : angular a s θ = angular b s θ := by
  have he : a s =ᶠ[𝓝 θ] b s :=
    (show ContinuousAt (fun t ↦ (s,t)) θ by fun_prop).tendsto.eventually h
  exact he.deriv_eq

theorem Coincide.local_eq (h : Coincide a b s θ) :
    Coincide (radial a) (radial b) s θ ∧ Coincide (angular a) (angular b) s θ := by
  have he := eventually_eventually_nhds.mpr h
  constructor
  · filter_upwards [he] with x hx
    exact Coincide.radial_eq (s := x.1) (θ := x.2) (a := a) (b := b) hx
  filter_upwards [he] with x hx
  exact Coincide.angular_eq (s := x.1) (θ := x.2) (a := a) (b := b) hx

theorem Coincide.lap_eq (h : Coincide a b s θ) (j : Polar) :
    lap j a s θ = lap j b s θ := by
  rw [lap,lap,h.local_eq.1.radial_eq,h.local_eq.2.angular_eq,h.radial_eq,h.angular_eq]

theorem Coincide.transport_eq (h : Coincide a b s θ) (j : Polar) :
    OpticalWKB.transport j a s θ = OpticalWKB.transport j b s θ := by
  rw [OpticalWKB.transport,OpticalWKB.transport,h.radial_eq,h.point]

theorem distance_lap (j : Polar) (s θ : ℝ) :
    lap j flat s θ = jac j s θ := by
  have hr : radial flat = fun _ _ ↦ 1 := by
    funext t u
    exact (hasDerivAt_id' t).deriv
  have ha : angular flat = fun _ _ ↦ 0 := by
    funext t u
    exact (hasDerivAt_const u t).deriv
  rw [lap,hr,ha]
  simp [radial,angular]

theorem phase_laplace {X : ChartMap} {n : ℝ} {φ : ScalarField}
    (h : PolarAt X j s θ) (hj : 0 < j s θ) (hs : n*‖radial X s θ‖^2 = 1)
    (hφ : SmoothField φ (X s θ)) (hp : Coincide (polarValue X φ) flat s θ) :
    laplace φ (X s θ) = n*jac j s θ := by
  rw [polar_laplace h hj hs hφ,hp.lap_eq,distance_lap]

#print axioms Coincide.point
#print axioms Coincide.radial_eq
#print axioms Coincide.angular_eq
#print axioms Coincide.local_eq
#print axioms Coincide.lap_eq
#print axioms Coincide.transport_eq
#print axioms distance_lap
#print axioms phase_laplace
end Helmholtz.Paper.WKB
end
