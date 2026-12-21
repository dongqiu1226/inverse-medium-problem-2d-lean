import P1S5GeometryControl
import P1S5RaySize

/-!
Class C. Lemma 5.5, source/main.tex 1629–1685.
The remaining hypotheses concern the geometry of the compactified
simple family. The conclusion now uses the physical double integral,
for any measurable representative of the planar L² class.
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

theorem lemma_5_5 {S : Set Medium}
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
    ∃ C : ℝ, 0 < C ∧ ∀ n ∈ S, ∀ v : Contrast, Supported v →
      ∀ f : Plane → ℝ, Measurable f → f =ᵐ[volume] (v : Plane → ℝ) →
      (∀ᵐ q ∂incomingMeasure b, IntegrableOn
        (fun t => f (actualFlow b n q t).1 / n.n (actualFlow b n q t).1) (Icc 0 (actualExit b n q))) ∧
      MemLp (rayIntegral n (actualFlow b) (actualExit b) f) 2 (incomingMeasure b) ∧
      negativeHalf v ≤ C * raySize b n f := by
  by_cases hne : S.Nonempty
  · have ht := ray_input_of_cylinders hne hs hr hrb hb hsr hc H hg ha hp E X T hx hm
    obtain ⟨C,hC,hc'⟩ := ht.2.2.2
    refine ⟨C,hC,?_⟩
    intro n hn v hv f hf he
    obtain ⟨hi,hL,he'⟩ := actual_size ht hn hv hf he
    refine ⟨hi,hL,?_⟩
    rw [he']
    exact hc' n hn v hv
  exact ⟨1,one_pos,fun n hn => (hne ⟨n,hn⟩).elim⟩

#print axioms lemma_5_5
end Helmholtz.Interfaces.RayForms
end
