import NextB1Santalo
import NextB1Polar

/-! Assemble the family of cylinders from physical data. The Santaló
mass, the internal polar pullback, and the entrance law all use the
same Liouville identity. No independent endpoint change, tube, clock
or finite flight time is passed to the ray estimate. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.OpticalVariation (seg spd Admissible competitor)
open Helmholtz.Simple.OpticalComparison (speed travel Allowed Minimizing)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.Rigidity (Traces time)
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Coeffs VariableArea)
open scoped Topology Real ContDiff ENNReal

set_option maxHeartbeats 3000000
variable {S : Set Medium} {s : Survey} {hs : SimpleFamily S}
    {n : Medium} {b : ℝ} {γ : OpticalComparison.Rays}

theorem allowed_admissible {t u : ℝ} {c : ℝ → Plane} (h : Allowed b t u c) :
    Admissible b (boundaryPoint b t) (boundaryPoint b u) c :=
  ⟨h.1.contDiffOn,h.2.1.trans (arc_point _ _),h.2.2.1.trans (arc_point _ _),
    fun _ ht => h.2.2.2 _ ht⟩

theorem length_identity (n : Medium) {c : ℝ → Plane} (h : ContDiff ℝ 1 c) :
    OpticalVariation.length n.n c = OpticalComparison.length (speed n) c := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [spd,(h.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ ht)]
  rfl

theorem minimizing_of_distance
    (ha : ∀ s t, Allowed b s t (γ s t)) (he : travel n γ = time b n.n) :
    Minimizing b n γ := by
  intro s t
  refine ⟨ha s t,?_⟩
  intro c hc
  rw [he]
  exact (competitor (allowed_admissible hc) n.n).trans_eq (length_identity _ hc.1)

theorem tube_of_distance (h : 1 < b) (hn : ContDiff ℝ 2 n.n)
    (ha : ∀ s t, Allowed b s t (γ s t)) (he : travel n γ = time b n.n)
    (ho : BoundaryODE b n γ) (hv : ContDiff ℝ 1 (V γ)) (hc : ContDiff ℝ 1 (tube γ)) :
    Tube b n γ :=
  ⟨h,hn,minimizing_of_distance ha he,ho,hv,hc⟩

theorem PolarInput.geometry (q : PolarInput s n) (h : Tube s.b n γ)
    {U ρ : Traces} (a : LapChart s.b n U) (r : LapRate s.b n ρ)
    (he : travel n γ = Rigidity.time s.b n.n) : BoundaryGeometry s.b n γ ρ := by
  obtain ⟨T,hT⟩ := q.finite
  exact h.geometry_of_area a r he (q.flow.bounded hT).area

theorem assemble (hne : S.Nonempty)
    {R c B : ℝ} (hR : s.D < R) (hc : 0 < c)
    (g : Param S → Coeffs) (hg : ∀ a, (g a).OnDisk R c B)
    (hv : @VariableArea (Param S) (TopologicalSpace.metrizableSpaceMetric _) R g)
    (q : ∀ a, PolarInput s (media hs a))
    (hm : ∀ a, Measurable (Function.uncurry (s.j (media hs a))))
    (hj : ∀ a, ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      s.j (media hs a) x y = s.j (media hs a) y x)
    (hi : ∀ a, OpticalIdentity s.D (media hs a) (s.j (media hs a)) (g a))
    (G : Param S → OpticalComparison.Rays) (U ρ : Param S → Traces)
    (ht : ∀ a, Tube s.b (media hs a) (G a))
    (ha : ∀ a, LapChart s.b (media hs a) (U a))
    (hr : ∀ a, LapRate s.b (media hs a) (ρ a))
    (he : ∀ a, travel (media hs a) (G a) = time s.b (media hs a).n)
    (hf : ∀ a, BoundaryLaunchFamily s.b (media hs a)) :
    Nonempty (CylinderAtlas s hs) := by
  have hsimple : ∀ a, SimpleDisc (media hs a) s.b := fun a => (ha a).simple
  obtain ⟨T,_,hT⟩ := common_clock hs hne hsimple
  refine ⟨⟨hsimple,R,c,B,hR,hc,g,hg,hv,fun a => (q a).record (hm a) (hj a) (hi a),
    fun a => (ht a).change (ha a) (hr a),fun a => (ht a).cylinder,fun _ => T,
    fun a => (ht a).chart (ha a) (hr a) (hT a _ (ht a)),?_⟩⟩
  intro a
  refine ⟨G a,ρ a,(q a).geometry (ht a) (ha a) (hr a) (he a),?_,
    (ht a).affine (hT a _ (ht a))⟩
  exact metric_variations_of_launch hs a (ht a).radius
    (ht a).minimizer (ht a).joint (hf a)

#print axioms tube_of_distance
#print axioms assemble
end Helmholtz.Simple.Upper.Incoming.Boundary
end
