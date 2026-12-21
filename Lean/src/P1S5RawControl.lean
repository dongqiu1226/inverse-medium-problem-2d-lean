import P1S5ActualFlow
import P1S5RawChart
import P1S5RayControl

/-!
Class C. Lemma 5.5, source/main.tex 1629–1685.
The flow, exit time and L² X-ray transform are fixed by the optical
equations and measure identity. The remaining inputs are the enlarged
simple disk, the geometric chart formulas and the endpoint variation.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1400000
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Coeffs VariableArea)

def actualTransform (b : ℝ) := opticalJ b (actualFlow b) (actualExit b)

theorem ray_input_of_raw_charts {S : Set Medium} (hne : S.Nonempty)
    (hs : SimpleFamily S) {r b : ℝ} (hr : 1 < r) (hrb : r < b)
    (hb : ∀ a, SimpleDisc (media hs a) b)
    {s c B : ℝ} (hsr : r < s) (hc : 0 < c)
    (H : Param S → Coeffs) (hg : ∀ a, (H a).OnDisk s c B)
    (ha : @VariableArea (Param S) (TopologicalSpace.metrizableSpaceMetric _) s H)
    (hp : ∀ a, RawChart (media hs a) r b (actualFlow b) (actualExit b) (H a))
    (G : Param S → Test 1 → OutData b)
    (hd : ∀ a, TangentialControl (G a))
    (hadj : ∀ a, ∃ V : Set (OutData b), Dense V ∧ ∀ g ∈ V, ∃ h : InData b,
      ∀ i : Test 1, inner ℝ (G a i) g = inner ℝ (actualTransform b (media hs a) i.val) h)
    (hgeom : ∀ a, GeometricVariation b (media hs a) (G a)) :
    RayInput S b (actualFlow b) (actualExit b) (actualTransform b) := by
  have hb' := hr.trans hrb
  have hflow := physical_flow (S:=range (media hs)) hb' (by
    rintro _ ⟨a,rfl⟩
    exact hb a)
  have hflow' : OpticalRays S b (actualFlow b) (actualExit b) :=
    ⟨hb',fun _ hn => hflow.2 _ (covers hs hn)⟩
  obtain ⟨T,hT,hu⟩ := uniform_time hs hne hflow
  have hch (a : Param S) := (hp a).derive hb'.le (hu a)
  have ht (a : Param S) : TestRays r (media hs a) b (actualFlow b) (actualExit b)
      (actualTransform b) := by
    obtain ⟨_,hF⟩ := (hch a).2
    exact hF.optical_tests r
  have hrep : RayRepresentation (range (media hs)) b (actualFlow b) (actualExit b)
      (actualTransform b) := by
    apply optical_representation
    rintro _ ⟨a,rfl⟩
    exact ⟨T,(hch a).2⟩
  exact ray_input_of_charts hne hs hr hrb hflow' (actualTransform b) hrep hsr hc ht
    hT.le hu H hg ha (fun a => (hch a).1) G hd hadj hgeom

#print axioms ray_input_of_raw_charts
end Helmholtz.Interfaces.RayForms
end
