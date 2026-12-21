import FinishB1Set

/-! Keep the recording radius and the actual two real amplitudes when
the polar source panels are glued. Both identities are needed on E₀,
where the transport chart no longer contains the pole. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Paper.WKB
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Simple.PhaseLift (Pair)
open Helmholtz.Simple.PhaseLift.Single
open Incoming Defect Defect.Cone MeasureTheory Set Metric Filter
open scoped ContDiff Real Topology
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {s : Survey} {g : Layout s}
  {H : Profile} {o : Observation} {a : Settings s} {d : Transport}

/-- We retain the *values* as well as their measurability and size. -/
def Records (s : Survey) (o : Observation) (S : Set Medium) (F : Medium → ℝ → Beam) :=
  ∀ n ∈ S, ∀ z ∈ separated s.b o.ρ,
    (F n z.2).a (pole s z.1) = boundaryBase s n z.1 z.2 ∧
    (F n z.2).b (pole s z.1) = boundaryCorrection s n z.1 z.2

theorem chart_records (q : FanAtlas H s o S a d) (hr : Relations H)
    (h₂ : TwoOrders H) (he : Records s o S q.p) :
    ∃ d' : Transport, ∃ u : BeamChart H s o S a d' q.threshold, Records s o S u.p := by
  obtain ⟨D,hD,hb⟩ := sourceBump_cost s d
  have hχ := receiver q.χ q.sizes.inner q.sizes.outer
  have h₁ : ∀ n ∈ S, ∀ k, q.threshold ≤ k → ∀ t,
      Gluing (d.changed hD) (q.p n t) n q.χ (sourceBump s d t) k (pole s t) := by
    intro n hn k hk t
    obtain ⟨hk',_,hε⟩ := q.large hk
    exact (q.panel n hn t).glue q.sizes hb hk' hε
  have h₃ : ∀ n ∈ S, ∀ k, q.threshold ≤ k → ∀ t,
      OuterRepresentation a (d.changed hD) (q.p n t) q.χ (sourceBump s d t) H k t := by
    intro n hn k hk t
    obtain ⟨hk',hK,hε⟩ := q.large hk
    let w := q.panel n hn t
    exact (w.annulus (hD:=hD) q.sizes hk' hK hε).representation hr h₂ hχ
      (w.glue q.sizes hb hk' hε) hk'
  exact ⟨d.changed hD,⟨q.χ,sourceBump s d,q.p,q.sizes.radius.le,q.sizes.disk,
    q.short,hχ,sourceBump_measurable s d,q.inside,q.circle,h₁,h₃⟩,he⟩

theorem recorded_chart (cy : CylinderAtlas s hs) (w : WaveGeometry g hs)
    (hr : Relations H) (h₂ : TwoOrders H) (hσ : Shell.HankelSymbol H) (hD : DiskFacts) :
    ∃ (o : Observation) (a : Settings s) (d : Transport) (K : ℝ),
      ∃ q : BeamChart H s o S a d K, o.ρ = 4*g.r ∧ Records s o S q.p := by
  classical
  obtain ⟨l⟩ := limits_exist g w.bound hr hσ hD
  let p := fun n hn => Classical.choice (w.optics n hn)
  let zeroBeam : Beam := ⟨0,0,0,0,contDiff_const⟩
  let F := fun n => if hn : n ∈ S then (p n hn).beam else fun _ => zeroBeam
  have hF (n : Medium) (hn : n ∈ S) : F n = (p n hn).beam := dif_pos hn
  have hp (n : Medium) (hn : n ∈ S) :
      ∃ panel : ∀ t, Panel s l.a l.d g.χ H l.K (4*w.A) (g.r/2) n (F n t) t,
        MatchedRays (p:=F n) panel (w.C*(2*s.b)) := by
    obtain ⟨_,h⟩ := cy.entry hn
    rw [hF n hn]
    exact ⟨_,(p n hn).matched l w.growth h.measurable (w.edges n hn).2.2.2.1⟩
  choose panel hpanel using hp
  have h₀ : 0 < s.b := zero_lt_one.trans (s.hd.trans s.hb)
  have hC := w.growth
  let q : MeasuredAtlas H s S l.a l.d :=
    ⟨g.χ,F,l.K,4*w.A,g.r/2,w.C*(2*s.b),by positivity,l.sizes,panel,hpanel⟩
  let o₀ : Observation := ⟨0,1,0,0,0,1,0,0,0,0,0,1,one_pos,le_rfl,le_rfl,le_rfl,
    one_pos,le_rfl,le_rfl,one_pos,0⟩
  let o := q.observation o₀
  have hρ : o.ρ = 4*g.r := by
    change 2*l.d.r = _
    rw [l.start]
    ring
  have he : Records s o S F := by
    intro n hn z hz
    rw [hF n hn]
    have hsep : 4*g.r ≤ ‖pole s z.1-pole s z.2‖ := by
      change o.ρ ≤ dist (pole s z.1) (pole s z.2) at hz
      rwa [hρ,dist_eq_norm] at hz
    have hd : g.r < ‖pole s z.1-pole s z.2‖ := by linarith [g.small]
    exact ⟨(p n hn).far_value (pole_norm _ _).le hd,((p n hn).correct _ _).symm⟩
  obtain ⟨d',u,hu⟩ := chart_records (q.atlas o₀) hr h₂ he
  exact ⟨o,l.a,d',_,u,hρ,hu⟩

#print axioms recorded_chart
end Helmholtz.Simple.Upper.Uniform
end
