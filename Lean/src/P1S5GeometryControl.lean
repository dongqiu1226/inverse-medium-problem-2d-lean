import P1S5EndpointControl
import P1S5CylinderVariation
import P1S5AffineTime
import P1S5CollarFlat

/-!
Class C. Lemma 5.5, source/main.tex 1629–1685.
Reduction to pointwise geometry and changes of variables.
Both the transform and the tangential tests are constructed.
No functional-analytic estimate or first variation is assumed.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1400000
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Coeffs VariableArea)
open Helmholtz.Simple

theorem ray_input_of_cylinders {S : Set Medium} (hne : S.Nonempty)
    (hs : SimpleFamily S) {r b : ℝ} (hr : 1 < r) (hrb : r < b)
    (hb : ∀ a, SimpleDisc (media hs a) b)
    {s c B : ℝ} (hsr : r < s) (hc : 0 < c)
    (H : Param S → Coeffs) (hg : ∀ a, (H a).OnDisk s c B)
    (ha : @VariableArea (Param S) (TopologicalSpace.metrizableSpaceMetric _) s H)
    (hp : ∀ a, RawChart (media hs a) r b (actualFlow b) (actualExit b) (H a))
    (E : Param S → EndpointChange b) (X : Param S → Cylinder) (T : Param S → ℝ)
    (hx : ∀ a, CylinderChart (X a) (E a) (media hs a) (actualFlow b) (actualExit b) (T a))
    (hm : ∀ a, ∃ γ p, BoundaryGeometry b (media hs a) γ p ∧
      MetricVariations b (media hs a) γ ∧ AffineParameter (X a) (T a) (media hs a) γ) :
    RayInput S b (actualFlow b) (actualExit b) (actualTransform b) := by
  have hb' := hr.trans hrb
  have hflow := physical_flow (S:=range (media hs)) hb' (by
    rintro _ ⟨a,rfl⟩
    exact hb a)
  obtain ⟨R,_,hu⟩ := uniform_time hs hne hflow
  refine ray_input_of_endpoint_charts hne hs hr hrb hb hsr hc H hg ha hp
    (fun a => (X a).tangentData b (T a)) E ?_ ?_
  · intro a
    apply Classical.choice
    obtain ⟨_,hF⟩ := ((hp a).derive hb'.le (hu a)).2
    exact (hx a).variation hF
  intro a
  obtain ⟨γ,p,h₁,h₂,h₃⟩ := hm a
  exact metric_variation h₁ h₂ (affinely_timed h₃)
    (fun _ _ _ hd => collar_flat hb' h₁.1 h₁.2.1 hd.1 hd.2.1)

#print axioms ray_input_of_cylinders
end Helmholtz.Interfaces.RayForms
end
