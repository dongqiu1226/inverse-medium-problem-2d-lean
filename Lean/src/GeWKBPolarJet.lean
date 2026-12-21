import GeWKBSchwarz

/-!
Lemma 5.2, line 1512. Classification C.
The optical radial and transverse velocities satisfy Xθ = j R Xs.
The angular acceleration formula is a consequence of this relation
and the mixed derivative identity, with no Laplacian assumption.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

def PolarAt (X : ChartMap) (j : Polar) (s θ : ℝ) :=
  SmoothChart X s θ ∧ DifferentiableAt ℝ (Function.uncurry j) (s,θ) ∧
  (∀ᶠ p in 𝓝 (s,θ), angular X p.1 p.2 = j p.1 p.2 • quarter (radial X p.1 p.2))

variable {X : ChartMap} {j : Polar} {s θ : ℝ}

theorem PolarAt.at_point (h : PolarAt X j s θ) :
    angular X s θ = j s θ • quarter (radial X s θ) := h.2.2.self_of_nhds

theorem PolarAt.radial_mixed (h : PolarAt X j s θ) :
    angular (radial X) s θ =
      radial j s θ • quarter (radial X s θ) +
        j s θ • quarter (radial (radial X) s θ) := by
  have he : (fun t ↦ angular X t θ) =ᶠ[𝓝 s]
      fun t ↦ j t θ • quarter (radial X t θ) :=
    (show ContinuousAt (fun t ↦ (t,θ)) s by fun_prop).tendsto.eventually h.2.2
  have hj := (horizontal (H := j) h.2.1).differentiableAt.hasDerivAt
  have hv := (horizontal (H := radial X) h.1.radial.1).differentiableAt.hasDerivAt
  rw [h.1.interchange]
  exact he.deriv_eq.trans ((hj.smul (quarter.hasFDerivAt.comp_hasDerivAt s hv)).deriv.trans (add_comm _ _))

theorem PolarAt.transverse (h : PolarAt X j s θ) :
    angular (angular X) s θ =
      angular j s θ • quarter (radial X s θ) +
      j s θ • (radial j s θ • (-radial X s θ) +
        j s θ • (-radial (radial X) s θ)) := by
  have he : (angular X s) =ᶠ[𝓝 θ] fun t ↦ j s t • quarter (radial X s t) :=
    (show ContinuousAt (fun t ↦ (s,t)) θ by fun_prop).tendsto.eventually h.2.2
  have hj := (vertical (H := j) h.2.1).differentiableAt.hasDerivAt
  have hv := (vertical (H := radial X) h.1.radial.1).differentiableAt.hasDerivAt
  have hh : angular (angular X) s θ = angular j s θ • quarter (radial X s θ) +
      j s θ • quarter (angular (radial X) s θ) :=
    he.deriv_eq.trans ((hj.smul (quarter.hasFDerivAt.comp_hasDerivAt θ hv)).deriv.trans (add_comm _ _))
  rw [hh,h.radial_mixed,map_add,map_smul,map_smul,quarter_twice,quarter_twice]

theorem PolarAt.unit (h : PolarAt X j s θ) :
    ∀ᶠ t in 𝓝 s, HasDerivAt (fun u ↦ X u θ) (radial X t θ) t := by
  have hh := (show ContinuousAt (fun t ↦ (t,θ)) s by fun_prop).tendsto.eventually h.1.1
  filter_upwards [hh] with t ht
  exact (horizontal (H := X) ht).differentiableAt.hasDerivAt

theorem PolarAt.circle (h : PolarAt X j s θ) :
    ∀ᶠ t in 𝓝 θ, HasDerivAt (X s) (angular X s t) t := by
  have hh := (show ContinuousAt (fun t ↦ (s,t)) θ by fun_prop).tendsto.eventually h.1.1
  filter_upwards [hh] with t ht
  exact (vertical (H := X) ht).differentiableAt.hasDerivAt

#print axioms PolarAt.at_point
#print axioms PolarAt.radial_mixed
#print axioms PolarAt.transverse
#print axioms PolarAt.unit
#print axioms PolarAt.circle
end Helmholtz.Paper.WKB
end
