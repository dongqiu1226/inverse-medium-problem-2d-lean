import P1S5NormalLift
import P1S5Trace
import Helmholtz.P1S5CompactTests

/-!
Class C. Lemma 5.5, source/main.tex 1629–1685.
The analytic compactness, coercivity modulo compact terms, continuity
of the normal tests and regularity of distributional kernels are all
proved internally. Geometric identities on the simple closure,
tangential variation and the existence of the actual rays remain.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Polar (Coeffs VariableArea)
open Helmholtz.P1S5Prior MeasureTheory Set
set_option maxHeartbeats 1500000

theorem ray_input_of_charts {S : Set Medium} (hne : S.Nonempty)
    (hs : SimpleFamily S) {r b : ℝ} (hr : 1 < r) (hrb : r < b)
    {u : Rays} {τ : ExitTimes} (hrays : OpticalRays S b u τ)
    (J : Medium → Contrast → InData b)
    (hrep : RayRepresentation (range (media hs)) b u τ J)
    {s c B : ℝ} (hsr : r < s) (hc : 0 < c)
    (ht : ∀ a, TestRays r (media hs a) b u τ J)
    {T : ℝ} (hT : 0 ≤ T) (hu : ∀ a, ∀ᵐ q ∂incomingMeasure b, τ (media hs a) q ≤ T)
    (H : Param S → Coeffs) (hg : ∀ a, (H a).OnDisk s c B)
    (ha : @VariableArea (Param S) (TopologicalSpace.metrizableSpaceMetric _) s H)
    (hp : ∀ a, Chart (media hs a) r b u τ (H a))
    (G : Param S → Test 1 → OutData b)
    (hd : ∀ a, TangentialControl (G a))
    (hadj : ∀ a, ∃ V : Set (OutData b), Dense V ∧ ∀ g ∈ V, ∃ h : InData b,
      ∀ i : Test 1, inner ℝ (G a i) g = inner ℝ (J (media hs a) i.val) h)
    (hgeom : ∀ a, GeometricVariation b (media hs a) (G a)) :
    RayInput S b u τ J := by
  have hS : RayRepresentation S b u τ J := fun n hn => hrep n (covers hs hn)
  have hr' := hr.trans hsr
  obtain ⟨K,hK,hk⟩ := expanded_compact_ray hne hs hS (B:=B) hr' hc (by
    intro n hn
    obtain ⟨a,rfl⟩ := covers hs hn
    exact ((hp a).geometry (hg a)).restrict hr)
  letI : MetricSpace (Param S) := TopologicalSpace.metrizableSpaceMetric _
  let : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  choose N hcont hpair using normal_lift hr' hsr hc hg ha hrep ht hp
  have he (a : Param S) (v : Contrast) (hv : Supported v) (i : Test r) :
      inner ℝ (down v) (N i a) = inner ℝ (J (media hs a) v) (J (media hs a) i.val) :=
    hpair i a v hv
  refine ⟨hs,hrays,hS,bounded_tests hr hrb (media hs) (covers hs) J (fun a i => N i a) G
    hrep hK hk hcont (uniform_trace hs hne ht hT hu) he ?_ hd hadj hgeom⟩
  intro a z hz h
  exact geometric_regularity (show media hs a ∈ range (media hs) from ⟨a,rfl⟩)
    (media_spec hs a).2.2.1 hr hsr hc hrep (ht a) ((hp a).geometry (hg a))
    (fun i => N i a) (he a) hz h

#print axioms ray_input_of_charts
end Helmholtz.Interfaces.RayForms
end
