import HourBSantalo

/-! A common family of phase-space charts for the stationary and rigidity
proofs. In particular there are no independent Santaló, null-pullback,
entrance, inverse-ray-bound or polar-integration hypotheses for the survey. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Coeffs VariableArea)
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff ENNReal Real
set_option maxHeartbeats 2000000

variable {S : Set Medium} {s : Survey} {hs : SimpleFamily S} {n : Medium}

structure PolarRecord (s : Survey) (n : Medium) (g : Coeffs) : Prop where
  area : FullLiouville n s.b (actualFlow s.b) (actualExit s.b) (s.entry n)
  center : Through n (actualExit s.b) (s.entry n) (s.center n)
  rows : InteriorPolar s.D n (actualFlow s.b) (actualExit s.b)
    (s.entry n) (s.center n) (s.j n)
  measurable : Measurable (Function.uncurry (s.j n))
  symmetric : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → s.j n x y = s.j n y x
  identity : OpticalIdentity s.D n (s.j n) g

structure CylinderAtlas (s : Survey) (hs : SimpleFamily S) where
  simple : ∀ a, SimpleDisc (media hs a) s.b
  R : ℝ
  lower : ℝ
  upper : ℝ
  radius : s.D < R
  positive : 0 < lower
  coefficients : Param S → Coeffs
  disk : ∀ a, (coefficients a).OnDisk R lower upper
  variableArea : @VariableArea (Param S) (TopologicalSpace.metrizableSpaceMetric _) R coefficients
  record : ∀ a, PolarRecord s (media hs a) (coefficients a)
  E : Param S → EndpointChange s.b
  X : Param S → Cylinder
  T : Param S → ℝ
  charts : ∀ a, CylinderChart (X a) (E a) (media hs a)
    (actualFlow s.b) (actualExit s.b) (T a)
  endpoint : ∀ a, ∃ γ p, BoundaryGeometry s.b (media hs a) γ p ∧
    MetricVariations s.b (media hs a) γ ∧ AffineParameter (X a) (T a) (media hs a) γ

theorem CylinderAtlas.input (h : CylinderAtlas s hs) :
    RayInput S s.b (actualFlow s.b) (actualExit s.b) (actualTransform s.b) := by
  by_cases he : S.Nonempty
  · refine ray_input_of_cylinders he hs s.hd s.hb h.simple h.radius h.positive
      h.coefficients h.disk h.variableArea ?_ h.E h.X h.T h.charts h.endpoint
    intro a
    have p := h.record a
    exact ⟨_,_,_,p.area,p.center,p.rows,p.measurable,p.symmetric,p.identity⟩
  exact ⟨hs,⟨s.hd.trans s.hb,fun n hn ↦ (he ⟨n,hn⟩).elim⟩,
    fun n hn ↦ (he ⟨n,hn⟩).elim,1,zero_lt_one,fun n hn ↦ (he ⟨n,hn⟩).elim⟩

theorem CylinderAtlas.entry (h : CylinderAtlas s hs) (hn : n ∈ S) :
    ∃ g, PolarRecord s n g := by
  obtain ⟨a,rfl⟩ := covers hs hn
  exact ⟨_,h.record a⟩

theorem CylinderAtlas.flight (h : CylinderAtlas s hs) (hn : n ∈ S) :
    ∃ T, FlightArea n s.b T (actualFlow s.b) (actualExit s.b) (s.entry n) := by
  have ho := physical_flow (S:=range (media hs)) (s.hd.trans s.hb) (by
    rintro _ ⟨a,rfl⟩
    exact h.simple a)
  obtain ⟨T,_,hu⟩ := uniform_time hs ⟨n,hn⟩ ho
  obtain ⟨a,rfl⟩ := covers hs hn
  exact ⟨T,((h.record a).area.bounded (hu a)).area⟩

theorem CylinderAtlas.rigidity (h : CylinderAtlas s hs) (hn : n ∈ S) :
    Rigidity.SantaloFormula s.b n.n (normalized s.b n) := by
  obtain ⟨_,hp⟩ := h.flight hn
  exact santalo_normalized h.input.2.1 hn hp

structure StationaryAtlas (s : Survey) (S : Set Medium) : Prop where
  fresnel : FiniteMorse.RealArc.FresnelLimit
  geom : ∀ n ∈ S, Geometry (s.model n) s.D s.c
  jets : ∀ n ∈ S, (s.model n).Regular s.D s.A
  periodic : ∀ n ∈ S, ∀ x ∈ ball (0:Plane) s.D,
    Function.Periodic (s.correct n x) (arclength s.b) ∧
    Function.Periodic (s.cosine n x) (arclength s.b)
  charts : ∀ T : ℝ, 0 < T → ∃ h : ChartSizes, ∀ n ∈ S,
    LocalCharts h (s.model n) (patch (arclength s.b) s.δ) s.D (arclength s.b) T
  orientation : ∀ n ∈ S, Oriented (s.model n) n s.b (actualFlow s.b)
    (actualExit s.b) (s.entry n) (s.center n)

theorem StationaryAtlas.valid (p : StationaryAtlas s S) (h : CylinderAtlas s hs) :
    s.Valid S := by
  have hr := h.input
  have hb := (s.hd.trans s.hb).le
  refine ⟨p.fresnel,hr,p.geom,p.jets,?_,p.charts,?_,?_,?_,fun _ hn ↦ entrance hr.2.1 hn,?_,p.orientation⟩
  · intro n hn x hx
    obtain ⟨ha,hc⟩ := p.periodic n hn x hx
    refine ⟨fun t ↦ ?_,ha,hc,fun t ↦ ?_⟩
    · exact congrArg (fun y ↦ s.j n y x) (period_point s t)
    exact congrArg (fun y ↦ OpticalVariation.distance s.b x y n.n) (period_point s t)
  · intro n hn
    obtain ⟨_,hf⟩ := h.flight hn
    exact hf.pullback hb
  · intro n hn
    obtain ⟨_,hp⟩ := h.entry hn
    exact hp.center
  · intro n hn
    obtain ⟨_,hf⟩ := h.flight hn
    exact hf.santalo hb
  intro n hn
  obtain ⟨_,hp⟩ := h.entry hn
  exact hp.rows.restrict s.hd

#print axioms CylinderAtlas.input
#print axioms StationaryAtlas.valid
#print axioms CylinderAtlas.rigidity
end Helmholtz.Simple.Upper.Incoming
end
