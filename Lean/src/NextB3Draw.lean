import NextB3Jacobi
import NextB3Measured
import NextB1Local

/-! A canonical real correction. Choice is made at the point of
emission and therefore respects every lift of the boundary parameter.
This explicitly ties the real field used for stationary phase to the
one convolved in the WKB remainder. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.P1S5Prior (covers)
open Helmholtz.Paper.Stationary
open Helmholtz.Paper.Stationary.Polar
open Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Incoming.Boundary.Jets (Comparable)
open Set Metric MeasureTheory Filter
open scoped Topology Real ContDiff
set_option maxHeartbeats 2400000

variable {n : Medium} {y x : Plane} {s : Survey}
  {r R Z γ A c C : ℝ} {S : Set Medium} {hs : SimpleFamily S}

def available (n : Medium) (y : Plane) (r R : ℝ) :=
  ∃ p : Source n y r R, SmoothFan n y p.X

open Classical in
def responseAt (r Z R : ℝ) (n : Medium) (y : Plane) : Plane → ℝ :=
  if g : Crop y Z R then
    if h : available n y r R then (h.choose.beam g).b else fun _ => 0
  else fun _ => 0

def emitted (b γ : ℝ) (n : Medium) (x : Plane) (t : ℝ) :=
  responseAt (γ/16) (1+15*γ/4) (1+31*γ/8) n (boundaryPoint b t) x

theorem emitted_periodic (s : Survey) (γ : ℝ) (n : Medium) (x : Plane) :
    Function.Periodic (emitted s.b γ n x) (arclength s.b) := by
  intro t
  have he : boundaryPoint s.b (t+arclength s.b) = boundaryPoint s.b t := period_point s t
  rw [emitted,he,emitted]

theorem response_reg (r Z R : ℝ) (n : Medium) (y : Plane) :
    ContDiff ℝ 1 (responseAt r Z R n y) := by
  unfold responseAt
  split
  · split
    · exact Source.correction_regular _ _
    exact contDiff_const
  exact contDiff_const

variable (d : Helmholtz.Simple.Upper.Incoming.Boundary.Collar hs γ) (hb : s.b = 1+γ) (hS : n ∈ S) (hn : ContDiff ℝ 5 n.n)

def chosen (d : Helmholtz.Simple.Upper.Incoming.Boundary.Collar hs γ) (hb : s.b = 1+γ) (hS : n ∈ S)
    (hn : ContDiff ℝ 5 n.n) (t : ℝ) :
    Source n (pole s t) (standard d hb).r (standard d hb).R :=
  (Actual.pole_source d hb hS hn t).choose

theorem chosen_regular (t : ℝ) : SmoothFan n (pole s t) (chosen d hb hS hn t).X :=
  (Actual.pole_source d hb hS hn t).choose_spec

theorem chosen_value (x : Plane) (t : ℝ) :
    emitted s.b γ n x t = ((chosen d hb hS hn t).beam ((standard d hb).crop t)).b x := by
  let g := standard d hb
  have h : available n (pole s t) g.r g.R := Actual.pole_source d hb hS hn t
  change responseAt g.r g.Z g.R n (pole s t) x = _
  rw [responseAt,dif_pos (g.crop t),dif_pos h]
  rfl

theorem record
    (hj : s.j n = localJ (1+3*γ) n) (he : s.correct n = emitted s.b γ n)
    (hc : Comparable n (1+3*γ) c C)
    (hA : ∀ t, RawBounds (chosen d hb hS hn t) (standard d hb).Z A) :
    Nonempty (Recorded (standard d hb) n A c C) := by
  let g := standard d hb
  have hR : g.R ≤ 1+4*γ := by
    change 1+31*γ/8 ≤ _
    linarith [d.pos]
  have h₁ : 1 ≤ g.R := (s.hd.trans (s.hb.trans (Recorded.size g))).le
  have hd : SmoothDisk n g.R := by
    obtain ⟨a,rfl⟩ := covers hs hS
    exact smooth_disk hs ⟨_,hS⟩ a (d.at_radius h₁ hR a)
  exact ⟨⟨chosen d hb hS hn,hd,hn.of_le (by norm_num),
    fun t => (chosen_regular d hb hS hn t).orbit,
    fun t u θ _ _ _ => (chosen_regular d hb hS hn t).equation
      (Recorded.base_large s t) hd.simple.2.1 u θ,
    fun x y hx hy => hc x y (by linarith [d.pos]) (by linarith [d.pos]),
    fun x y hx hy hxy => by
      rw [hj]
      exact localJ_eq (by linarith [d.pos]) (by linarith [d.pos]) hxy,hA,
    fun x t => by rw [he]; exact chosen_value d hb hS hn x t⟩⟩

#print axioms emitted_periodic
#print axioms chosen_value
#print axioms record
end Helmholtz.Simple.Upper.Defect.Cone
end
