import HourBOptics
import HourBHankel
import HourBJoint
import HourETrial

/-! Produce the survey for the measured problem from a fixed lens,
beam charts and ray analysis. The approximate field, free source,
outgoing Green solution and their remainders are constructed here.
Neither a Green kernel nor an H² correction estimate is a premise. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data (Medium Plane Forward)
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Radial (Profile)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift (Pair)
open Defect MeasureTheory Set Filter Metric
open scoped Real
set_option maxHeartbeats 2300000

variable {H : Profile} {S : Set Medium} {F : Forward} {m k K : ℝ}
  {s : Survey} {o : Observation} {n : Medium} {a : Settings s} {d : Transport}

def InteriorRays (s : Survey) (n : Medium) (p : ℝ → Beam) :=
  ∀ t, ∀ x ∈ ball (0:Plane) 1,
    (p t).φ x = (s.model n).travel x t ∧ (p t).a x = (s.model n).base x t ∧
      (p t).b x = (s.model n).correction x t

structure BeamChart (H : Profile) (s : Survey) (o : Observation) (S : Set Medium)
    (a : Settings s) (d : Transport) (K : ℝ) where
  χ : ScalarField
  η : ℝ → ScalarField
  p : Medium → ℝ → Beam
  radius : 1+2*d.r ≤ s.b
  disk : s.b < a.L
  short : o.ρ = 2*d.r
  outer : ReceiverCut χ a.L
  measurable : Measurable (fun z : Pair => η z.2 (pole s z.1))
  inside : ∀ n ∈ S, InteriorRays s n (p n)
  circle : ∀ n ∈ S, BoundaryRaysE s o n (p n)
  transport : ∀ n ∈ S, ∀ k : ℝ, K ≤ k → ∀ t, Gluing d (p n t) n χ (η t) k (pole s t)
  tail : ∀ n ∈ S, ∀ k : ℝ, K ≤ k → ∀ t, OuterRepresentation a d (p n t) χ (η t) H k t

def BeamChart.settings (q : BeamChart H s o S a d K) (N : ℝ) : Settings s :=
  {a with B := d.total N,hB := d.total_nonneg N,D := d.M,hD := d.hm}

def BeamChart.field (q : BeamChart H s o S a d K) (n : Medium) (k t : ℝ) :=
  trial s d (q.p n t) q.χ (q.η t) H k t

theorem BeamChart.interior_values (q : BeamChart H s o S a d K)
    (c : ClassicalFacts H) (h : TwoOrders H) (g : Geometry S)
    (hn : n ∈ S) (hk : 1 ≤ k) (hK : K ≤ k) (N : ℝ) :
    InteriorValues (q.settings N) (canonicalObservationE c h o) n k (q.field n k) := by
  have he (t : ℝ) (x : Plane) (hx : x ∈ ball (0:Plane) 1) :=
    (q.transport n hn k hK t).interior (H:=H) (a:=a) (zero_lt_one.trans_le hk)
      q.disk q.radius q.outer x hx
  refine ⟨(joint_green c h g hn hk s o).1,fun x t ↦ (q.p n t).smoothed d k x,?_,?_⟩
  · intro x hx t
    rw [← (q.inside n hn t x hx).2.2]
    exact (he t x hx).2
  intro x hx t
  obtain ⟨hφ,ha,_⟩ := q.inside n hn t x hx
  rw [← hφ,← ha]
  exact (he t x hx).1

theorem BeamChart.approximate (q : BeamChart H s o S a d K)
    (c : ClassicalFacts H) (h : TwoOrders H) (g : Geometry S) (hl : Lens s o S m) :
    ∃ (k₀ : ℝ) (a' : Settings s),
      Approximation H s (canonicalObservationE c h o) S k₀ a' := by
  obtain ⟨N,K',hN,hK',hcol⟩ := collar_uniform d h
  have hreg : ∀ n ∈ S, ContDiff ℝ 1 n.n := by
    obtain ⟨_,_,_,_,_,hS,_⟩ := g
    exact fun n hn ↦ (hS n hn).1
  refine ⟨max K K',q.settings N,?_⟩
  intro k hk
  have h₁ := le_of_max_le_left hk
  have h₂ := le_of_max_le_right hk
  have hk₁ := hK'.trans h₂
  have hk' := zero_lt_one.trans_le hk₁
  refine ⟨canonicalSourcesE c h s o hreg hk',commonE s d q.η H k,?_⟩
  intro n hn
  refine ⟨q.field n k,?_,q.interior_values c h g hn hk₁ h₁ N,?_⟩
  · intro t
    exact Gluing.defect (a:=q.settings N) c (hankel_away c.relations h) hk₁
      q.disk q.radius hN.le le_rfl (hcol k h₂) q.outer (q.transport n hn k h₁ t)
      (canonicalContinuousE c h s o (hreg n hn) hk' t) (q.tail n hn k h₁ t)
  intro v hv
  have hcircle := q.circle n hn
  exact trial_boundaryE (a:=a) (o:=canonicalObservationE c h o)
    (p:=q.p n) (η:=q.η) c hk' q.disk q.short hv.ge q.outer (q.transport n hn k h₁)
    (hl.short n hn) (joint_green c h g hn hk₁ s o).2 q.measurable
    ⟨hcircle.sign,hcircle.base,hcircle.correction,hcircle.rays⟩

def BeamData (H : Profile) (S : Set Medium) (m : ℝ) :=
  ∃ (s : Survey) (o : Observation) (a : Settings s) (d : Transport) (K : ℝ),
    s.Valid S ∧ Lens s o S m ∧ Nonempty (BeamChart H s o S a d K) ∧ RayAnalysis s S m

theorem beam_optics (c : ClassicalFacts H) (h : TwoOrders H) (g : Geometry S)
    (hb : BeamData H S m) : OpticalConstruction H S m := by
  obtain ⟨s,o,a,d,K,hv,hl,⟨q⟩,hr⟩ := hb
  obtain ⟨k₀,a',hp⟩ := q.approximate c h g hl
  refine ⟨s,canonicalObservationE c h o,k₀,a',hv,?_,hp,hr⟩
  exact ⟨hl.exponent,hl.family,hl.short,hl.regularity⟩

theorem beam_survey (c : ClassicalFacts H) (hJ : BesselNormalization H) (ht : TwoOrders H)
    (g : Geometry S) (hf : ForwardProblem S F) (h : BeamData H S m) :
    Diff.SurveyData S F m :=
  optical_survey c hJ g hf (beam_optics c ht g h)

#print axioms BeamChart.approximate
#print axioms beam_survey
end Helmholtz.Simple.Upper
end
