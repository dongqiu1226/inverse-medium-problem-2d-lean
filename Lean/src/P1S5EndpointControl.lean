import P1S5RawControl
import P1S5Tangential

/-!
Class C. Lemma 5.5, source/main.tex 1629–1685.
No analytic continuity, adjoint, or compactness estimate occurs
in the input. The tangential derivative is the one in the endpoint
variation on physical rays.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1400000
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Coeffs VariableArea)

theorem ray_input_of_endpoint_charts {S : Set Medium} (hne : S.Nonempty)
    (hs : SimpleFamily S) {r b : ℝ} (hr : 1 < r) (hrb : r < b)
    (hb : ∀ a, SimpleDisc (media hs a) b)
    {s c B : ℝ} (hsr : r < s) (hc : 0 < c)
    (H : Param S → Coeffs) (hg : ∀ a, (H a).OnDisk s c B)
    (ha : @VariableArea (Param S) (TopologicalSpace.metrizableSpaceMetric _) s H)
    (hp : ∀ a, RawChart (media hs a) r b (actualFlow b) (actualExit b) (H a))
    (G : Param S → Test 1 → OutData b)
    (E : Param S → EndpointChange b)
    (hv : ∀ a, EndpointVariation (E a) (G a) (actualTransform b (media hs a))
      (media hs a) (actualFlow b) (actualExit b))
    (hgeom : ∀ a, GeometricVariation b (media hs a) (G a)) :
    RayInput S b (actualFlow b) (actualExit b) (actualTransform b) := by
  have hb' := hr.trans hrb
  have hflow := physical_flow (S:=range (media hs)) hb' (by
    rintro _ ⟨a,rfl⟩
    exact hb a)
  obtain ⟨T,_,hu⟩ := uniform_time hs hne hflow
  obtain ⟨d,hd,_,hpos⟩ := uniform_positive hs hne
  refine ray_input_of_raw_charts hne hs hr hrb hb hsr hc H hg ha hp G ?_
    (fun a => (hv a).rows.adjoint) hgeom
  intro a
  obtain ⟨_,hF⟩ := ((hp a).derive hb'.le (hu a)).2
  exact (hv a).control hF hd (hpos a)

#print axioms ray_input_of_endpoint_charts
end Helmholtz.Interfaces.RayForms
end
