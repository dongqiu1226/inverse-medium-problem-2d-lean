import GeWKBJacobi

/-!
Lemma 5.2, lines 1478–1514. Classification C.
Transport the positive orientation of the flat initial collar through
the absence of conjugate points. No positive lower bound is assumed.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {X : ChartMap} {n : ScalarField} {s t r θ : ℝ}

theorem GeodesicSegment.density_pos (h : GeodesicSegment n X s θ)
    (hr : r ∈ Icc (0:ℝ) s) (hj : 0 < angularDensity n X r θ)
    (hn : ∀ t ∈ Icc r s, angular X t θ ≠ 0) :
    ∀ t ∈ Icc r s, 0 < angularDensity n X t θ := by
  intro t ht
  have hs : Icc r t ⊆ Icc (0:ℝ) s := Icc_subset_Icc hr.1 ht.2
  have hc : ContinuousOn (fun u ↦ angularDensity n X u θ) (Icc r t) := by
    intro u hu
    exact (horizontal (H := angularDensity n X)
      (h.2 u (hs hu)).density_diff).continuousAt.continuousWithinAt
  by_contra! hg
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' ht.1 hc (show (0:ℝ) ∈ Icc _ _ from ⟨hg,hj.le⟩)
  exact h.density_ne (hs hu) (hn u ⟨hu.1,hu.2.trans ht.2⟩) he

def PolarRays (n : ScalarField) (X : ChartMap) (s θ : ℝ) :=
  ∀ᶠ z in 𝓝 (s,θ), 0 < z.1 ∧ GeodesicSegment n X z.1 z.2

theorem PolarRays.chart (h : PolarRays n X s θ) : PolarAt X (angularDensity n X) s θ := by
  have hs : 0 < s ∧ GeodesicSegment n X s θ := (show ∀ᶠ z in 𝓝 (s,θ), 0 < z.1 ∧ GeodesicSegment n X z.1 z.2 from h).self_of_nhds
  have ht := hs.2.2 s ⟨hs.1.le,le_rfl⟩
  refine ⟨ht.1,ht.density_diff,?_⟩
  filter_upwards [h] with z hz
  exact hz.2.transverse ⟨hz.1.le,le_rfl⟩

theorem PolarRays.speed (h : PolarRays n X s θ) :
    n (X s θ)*‖radial X s θ‖^2 = 1 := by
  have hs : 0 < s ∧ GeodesicSegment n X s θ := (show ∀ᶠ z in 𝓝 (s,θ), 0 < z.1 ∧ GeodesicSegment n X z.1 z.2 from h).self_of_nhds
  exact (hs.2.2 s ⟨hs.1.le,le_rfl⟩).speed

theorem PolarRays.positive (h : PolarRays n X s θ)
    (hr : r ∈ Ioc (0:ℝ) s) (hj : angularDensity n X r θ = r)
    (hn : ∀ t ∈ Icc r s, angular X t θ ≠ 0) : 0 < angularDensity n X s θ := by
  have hs : 0 < s ∧ GeodesicSegment n X s θ := (show ∀ᶠ z in 𝓝 (s,θ), 0 < z.1 ∧ GeodesicSegment n X z.1 z.2 from h).self_of_nhds
  exact hs.2.density_pos ⟨hr.1.le,hr.2⟩ (hr.1.trans_eq hj.symm) hn s ⟨hr.2,le_rfl⟩

#print axioms GeodesicSegment.density_pos
#print axioms PolarRays.chart
#print axioms PolarRays.speed
#print axioms PolarRays.positive
end Helmholtz.Paper.WKB
end
