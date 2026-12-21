import NextB3Family
import GeCriticalJacobi
import HourBCylinder

/-! Connect the simple critical points to the Jacobi fields of the
same geodesic. The identities are for the actual disk distance.
No Hessian identity or nonstationary chart is an input. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms Helmholtz.P1S5Prior
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open Helmholtz.Paper.Stationary.Critical
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1700000

def Survey.withPatch (s : Survey) (δ : ℝ) (hδ : 0 < δ) : Survey :=
  {s with δ := δ, hδ := hδ}

@[simp] theorem Survey.patch_model (s : Survey) (δ : ℝ) (hδ : 0 < δ) :
    (s.withPatch δ hδ).model = s.model := rfl

namespace Adaptive
variable {s : Survey} {n : Medium} {R H m W : ℝ} {V : Directions}
  {S : Set Medium} {hs : SimpleFamily S}

structure Geodesics (s : Survey) (n : Medium) (V : Directions) (R : ℝ) : Prop where
  larger : s.D < R
  smaller : R < s.b
  bound : s.c ≤ angleFloor s.b R
  heading : Heading (s.model n) s.b R n.n V
  jacobi : ∀ q, Distinct R q → ∀ t, V q.1 t = V q.2 t →
    JacobiAlong (s.model n) s.b V q t
  growth : ∀ q, Distinct R q → s.c*gapRadius q ≤ (s.model n).jacobi q
  end_dir : ∀ q, Distinct s.D q → ∀ e,
    V q.1 (s.endpoint n q e) = V q.2 (s.endpoint n q e)
  through : ∀ q, Distinct s.D q → ∀ t, V q.1 t = V q.2 t →
    ∃ e, chord (arclength s.b) (s.endpoint n q e) t = 0
  two : ∀ q, Distinct s.D q → ∀ e,
    chord (arclength s.b) (s.endpoint n q e) (s.endpoint n q (!e)) ≠ 0

namespace Geodesics
variable (h : Geodesics s n V R)
include h

theorem simple (q : PairX) (hq : Distinct R q) (t : ℝ)
    (ht : deriv (reducedPhase (s.model n) q) t = 0) :
    d2 (reducedPhase (s.model n) q) t ≠ 0 := by
  have hR := s.hd.trans h.larger
  have he := (h.heading.critical hR h.smaller hq t).mp ht
  have hj := h.jacobi q hq t he
  have hh := h.heading.hessian hR h.smaller hq he hj
  have hm := s.hc.trans_le (h.bound.trans (h.heading.cosine hR h.smaller hq.1 t).2.1)
  have hJ := (mul_pos s.hc hq.gap).trans_le (h.growth q hq)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hx,hy,hx',hy',_⟩ := hj
  have h₁ := hx.trans_eq hx'.symm
  have h₂ := hy.trans_eq hy'.symm
  have hρ := hq.gap
  rw [d2_iter]
  apply abs_pos.mp
  change 0 < |iteratedDeriv 2 (scaled (s.model n) q) t|
  rw [hh]
  positivity

theorem only (q : PairX) (hq : Distinct s.D q) :
    OnlyEnds (s.model n) q (arclength s.b) := by
  intro t ht
  exact h.through q hq t ((h.heading.critical (s.hd.trans h.larger) h.smaller
    (extend_pair h.larger hq) t).mp ht)

theorem critical (q : PairX) (hq : Distinct s.D q) (e : Bool) :
    deriv (reducedPhase (s.model n) q) ((s.model n).endpoint q e) = 0 :=
  (h.heading.critical (s.hd.trans h.larger) h.smaller
    (extend_pair h.larger hq) _).mpr (h.end_dir q hq e)

theorem geometry (hj : Measurable (Function.uncurry (s.j n)))
    (hm : Measurable (Function.uncurry (s.cosine n)))
    (he : ∀ e, Measurable (fun q => s.endpoint n q e)) :
    Geometry (s.model n) s.D s.c := by
  have hR := s.hd.trans h.larger
  have hb := hR.trans h.smaller
  have hu : s.c ≤ 1 := by
    apply h.bound.trans
    unfold angleFloor
    rw [div_le_iff₀ (by linarith : 0 < 2*s.b)]
    linarith
  refine ⟨s.hc,hu,hj,fun e => hm.comp (measurable_fst.prodMk (he e)),?_⟩
  intro q hq
  have hq' := extend_pair h.larger hq
  exact ⟨h.growth q hq',fun e => h.heading.endpoint hR h.smaller hq' h.bound
    (h.end_dir q hq e) (h.jacobi _ hq' _ (h.end_dir q hq e))⟩
end Geodesics

structure Family (s : Survey) (hs : SimpleFamily S) (R H m W : ℝ) where
  V : Param S → Directions
  physical : ∀ a, Geodesics s (media hs a) (V a) R
  outer : s.D < R
  positive : 0 < H
  slow : 0 < m
  low : m ≤ 1
  high : 1 ≤ W
  jets : ∀ n ∈ S, Mixed (s.model n) R H
  joint : JointSlab (fun a => s.model (media hs a)) s.D (arclength s.b)
  angular : ∀ n ∈ S, ∀ q, Distinct s.D q → AngleLaw (s.model n) q m W H

namespace Family
variable (h : Family s hs R H m W)
include h

theorem rays :
    Rays (fun a => s.model (media hs a)) {a | media hs a ∈ S} R s.D (arclength s.b) H m W where
  radius := h.outer
  length := by
    have hb := zero_lt_one.trans (s.hd.trans s.hb)
    unfold arclength
    positivity
  basic := by
    intro a x hx
    have hh := h.physical a
    exact ⟨(hh.heading.2 x hx).2.1,fun t =>
      (hh.heading.second (s.hd.trans hh.larger) hh.smaller hx t).differentiableAt⟩
  jets := fun a ha => h.jets _ ha
  joint := h.joint
  lap := fun a x _ t => congrArg (fun y => OpticalVariation.distance s.b x y (media hs a).n)
    (period_point s t)
  simple := fun a => (h.physical a).simple
  pos := h.positive
  slow := h.slow
  straight := h.low
  fast := h.high
  angles := fun a ha => h.angular _ ha
  only := fun a => (h.physical a).only
  critical := fun a => (h.physical a).critical
  distinct := fun a => (h.physical a).two

theorem charts :
    ∃ δ, 0 < δ ∧ HasCharts S s.model s.D (arclength s.b) δ := by
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  apply h.rays.charts
  intro n hn
  obtain ⟨a,rfl⟩ := covers hs hn
  exact ⟨a,hn,rfl⟩

theorem stationary (cyl : Incoming.CylinderAtlas s hs)
    (hF : FiniteMorse.RealArc.FresnelLimit)
    (jet : ∀ n ∈ S, (s.model n).Regular s.D s.A)
    (endpoints : ∀ n ∈ S, ∀ e, Measurable (fun q => s.endpoint n q e))
    (periodic : ∀ n ∈ S, ∀ x ∈ ball (0:Plane) s.D,
      Function.Periodic (s.correct n x) (arclength s.b) ∧
      Function.Periodic (s.cosine n x) (arclength s.b))
    (orientation : ∀ n ∈ S, Oriented (s.model n) n s.b (actualFlow s.b)
      (actualExit s.b) (s.entry n) (s.center n)) :
    ∃ δ, ∃ hδ : 0 < δ, Incoming.StationaryAtlas (s.withPatch δ hδ) S := by
  obtain ⟨δ,hδ,hh⟩ := h.charts
  refine ⟨δ,hδ,hF,?_,jet,periodic,hh,orientation⟩
  intro n hn
  obtain ⟨a,rfl⟩ := covers hs hn
  exact (h.physical a).geometry (cyl.record a).measurable (jet _ hn).2.2.2.2.1
    (endpoints _ hn)
end Family

#print axioms Geodesics.geometry
#print axioms Family.stationary
end Adaptive
end Helmholtz.Simple.Upper
end
