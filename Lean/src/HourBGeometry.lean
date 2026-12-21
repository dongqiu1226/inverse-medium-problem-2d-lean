import HourBUniform

/-! End-to-end construction using a single set of physical cylinders,
stationary data, unwrapped exit charts and ray beams. The survey is
computed from these charts, including both Santaló laws. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data (Medium Forward Plane)
open Helmholtz.Interfaces (SimpleFamily radial)
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Radial (Profile)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Paper.WKB
open Defect Set MeasureTheory Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 2200000

variable {S : Set Medium} {s : Survey} {o : Observation} {hs : SimpleFamily S}
    {n : Medium} {H : Profile} {a : Settings s} {d : Transport} {K m : ℝ} {F : Forward}

theorem smooth_boundary (b : ℝ) : ContDiff ℝ 2 (boundaryPoint b) := by
  rw [show boundaryPoint b = fun t ↦ b • radial (t/b) by
    funext t; exact (position_eq b t).symm]
  unfold radial
  fun_prop

theorem SingleTime.away (p : SingleTime s o n) : Rigidity.Away s.b n.n := by
  intro x y hxy
  have h₁ : ContDiff ℝ 1 (D₁ (regularTime s n)) :=
    contDiff_one_iff_fderiv.mpr ⟨p.regular.2.1,p.regular.2.2.1.continuous⟩
  have h₂ : ContDiff ℝ 2 (Function.uncurry (regularTime s n)) := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_fderiv]
    exact ⟨p.regular.1,by simp,h₁⟩
  have hp : ContDiffAt ℝ 2 (Function.uncurry (chordTime s)) (x,y) := by
    have hc := smooth_boundary s.b
    have hu : ContDiff ℝ 2 (fun z : Pair ↦ boundaryPoint s.b z.1-boundaryPoint s.b z.2) :=
      (hc.comp contDiff_fst).sub (hc.comp contDiff_snd)
    change ContDiffAt ℝ 2 (fun z : Pair => dist (boundaryPoint s.b z.1) (boundaryPoint s.b z.2)) (x,y)
    simp only [dist_eq_norm]
    exact (contDiffAt_norm ℝ (sub_ne_zero.mpr hxy)).comp (x,y) hu.contDiffAt
  have he : Rigidity.time s.b n.n = regularTime s n + chordTime s := by
    rw [regularTime,sub_add_cancel,times]
  rw [he]
  exact h₂.contDiffAt.add hp

structure GeometricTimes (s : Survey) (o : Observation) (S : Set Medium) (m : ℝ) : Prop where
  exponent : m = order o.degree o.β
  time : ∀ n ∈ S, SingleTime s o n

def BeamChartEnlarged (q : BeamChart H s o S a d K) (B : ℝ) :
    BeamChart H s (enlarged s o B) S a d K where
  χ := q.χ
  η := q.η
  p := q.p
  radius := q.radius
  disk := q.disk
  short := q.short
  outer := q.outer
  measurable := q.measurable
  inside := q.inside
  circle := by
    intro n hn
    have t := q.circle n hn
    exact ⟨t.sign,t.base,t.correction,t.rays⟩
  transport := q.transport
  tail := q.tail

theorem GeometricTimes.lens (p : GeometricTimes s o S m)
    (h : CylinderAtlas s hs) (q : BeamChart H s o S a d K) {B : ℝ}
    (hB : ∀ n ∈ S, ∀ x, |n.n x-1| ≤ B) : Lens s (enlarged s o B) S m := by
  refine ⟨p.exponent,?_,?_,?_⟩
  · intro n hn
    obtain ⟨U,hu⟩ := (p.time n hn).exit
    exact ⟨U,normalized s.b n,⟨collar n s.b,(p.time n hn).away,
      normalized_lens (s.hd.trans s.hb) (h.input.2.1.2 _ hn).1 hu⟩,h.rigidity hn⟩
  · intro n _
    have hρ : o.ρ ≤ s.b - 1 := by linarith [q.short,q.radius]
    exact common_strip (s.hd.trans s.hb) n hρ
  intro n hn n' hn'
  exact (p.time n hn).bounds (p.time n' hn') (hB n hn) (hB n' hn')

def ChartData (H : Profile) (S : Set Medium) (m : ℝ) :=
  ∃ (hs : SimpleFamily S) (s : Survey) (o : Observation) (a : Settings s)
    (d : Transport) (K : ℝ), Nonempty (CylinderAtlas s hs) ∧ StationaryAtlas s S ∧
      GeometricTimes s o S m ∧ Nonempty (BeamChart H s o S a d K) ∧ RayAnalysis s S m

theorem charts_to_beams (g : Geometry S) (h : ChartData H S m) : BeamData H S m := by
  obtain ⟨_,B,_,_,_,hB,_⟩ := g
  obtain ⟨hs,s,o,a,d,K,⟨hc⟩,hp,ht,⟨q⟩,hr⟩ := h
  refine ⟨s,enlarged s o B,a,d,K,hp.valid hc,ht.lens hc q ?_,⟨BeamChartEnlarged q B⟩,hr⟩
  exact fun n hn ↦ (hB n hn).2.2

theorem chart_survey (c : ClassicalFacts H) (hJ : BesselNormalization H)
    (ht : TwoOrders H) (g : Geometry S) (hf : ForwardProblem S F) (h : ChartData H S m) :
    Diff.SurveyData S F m :=
  beam_survey c hJ ht g hf (charts_to_beams g h)

#print axioms SingleTime.away
#print axioms charts_to_beams
#print axioms chart_survey
end Helmholtz.Simple.Upper.Incoming
end
