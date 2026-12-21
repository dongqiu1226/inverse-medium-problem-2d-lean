import NextB1Segment

/-! Optical spreading is chosen from the actual endpoint geodesic
and the Gaussian curvature of n dx². The Volterra formula defines it
on both sides of the diagonal. There is no independent symmetry input. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.WFB1.Rays (gauss gauss_regular)
open Helmholtz.WFB1.Jacobi (Path FieldAt coeff coeff_area)
open Helmholtz.P1S5Polar (Polar Joint Coeffs coords radius radius_pos endpoint_coords)
open Helmholtz.P1S5Symbol (fourth)
open scoped Topology Real ContDiff unitInterval
set_option maxHeartbeats 2100000

variable {n : Medium} {b R : ℝ} {x y : Plane} {s : Survey} {g : Coeffs}

open Classical in
def curvature (n : Medium) (x y : Plane) : Path :=
  if h : Continuous (fun t : ↥I => gauss n (path n x y t)) then
    ⟨_,h⟩ else 0

def spreading (n : Medium) (x y : Plane) :=
  Jacobi.value (distance n x y) (curvature n x y)

def profile (n : Medium) (p : Polar) := curvature n p.1 (endPoint p)

def corrected (n : Medium) (g : Coeffs) := coeff g (profile n)

theorem ValidPair.curvature_eq (h : ValidPair n b x y) (hn : ContDiff ℝ 4 n.n) (t : I) :
    curvature n x y t = gauss n (path n x y t) := by
  have hc : Continuous (fun u : ↥I => gauss n (path n x y u)) :=
    (gauss_regular hn).continuous.comp (h.c1.continuous.comp continuous_subtype_val)
  rw [curvature,dif_pos hc]
  rfl

theorem ValidPair.spread_symm (h : ValidPair n b x y) (hn : ContDiff ℝ 4 n.n) :
    spreading n x y = spreading n y x := by
  by_cases he : x = y
  · rw [he]
  apply Jacobi.symmetry (h.positive he) h.symmetric
  intro t
  rw [h.flip.curvature_eq hn,h.curvature_eq hn,path,path,h.reverse,back]
  change gauss n (link n x y (1-(1-(t:ℝ)))).1 = gauss n (link n x y (t:ℝ)).1
  rw [sub_sub_cancel]

theorem ValidPair.scaled (h : ValidPair n b x y) (he : x ≠ y) :
    FieldAt (distance n x y) (curvature n x y) (spreading n x y) :=
  Jacobi.field (h.positive he) _

theorem corrected_formula (he : x ≠ y)
    (hd : distance n x y = radius (x,y) * g.D (coords (x,y))) :
    spreading n x y =
      radius (x,y) * (corrected n g).D (coords (x,y)) * (corrected n g).J (coords (x,y)) := by
  have hk : profile n (coords (x,y)) = curvature n x y := by
    rw [profile,endPoint,endpoint_coords (x,y) he]
    rfl
  rw [spreading,Jacobi.value,hd,corrected,coeff_area,hk]
  rfl

structure Expansion (n : Medium) (R : ℝ) (g : Coeffs) : Prop where
  metric : ∀ p ∈ sector R, 0 < p.2.1 →
    distance n p.1 (endPoint p) = p.2.1 * g.D p
  weights : ∀ p ∈ sector R,
    (fourth n p.1)⁻¹ * (fourth n (endPoint p))⁻¹ = g.W p

theorem Expansion.pair (h : Expansion n R g) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (he : x ≠ y) :
    spreading n x y =
      radius (x,y) * (corrected n g).D (coords (x,y)) * (corrected n g).J (coords (x,y)) ∧
    (fourth n x)⁻¹ * (fourth n y)⁻¹ = (corrected n g).W (coords (x,y)) := by
  have hp := sector_pair hx hy he
  have hd := h.metric _ hp (radius_pos (p:=(x,y)) he)
  have hw := h.weights _ hp
  rw [endPoint,endpoint_coords (x,y) he] at hd hw
  exact ⟨corrected_formula he hd,hw⟩

theorem Expansion.full (h : Expansion n R g) (hr : s.D ≤ R) (hj : s.j n = spreading n) :
    FullIdentityE s n (corrected n g) := by
  intro x hx y hy hxy
  rw [hj]
  exact h.pair ((mem_ball_zero_iff.mp hx).le.trans hr)
    ((mem_ball_zero_iff.mp hy).le.trans hr) hxy

theorem Expansion.optical (h : Expansion n R g) (hr : s.D ≤ R)
    (hs : SimpleDisc n R) (hn : ContDiff ℝ 4 n.n) (hj : s.j n = spreading n) :
    OpticalIdentity s.D n (s.j n) (corrected n g) := by
  intro x hx y hy hxy
  have hy' := ball_subset_ball s.hd.le hy
  have hp : ValidPair n R x y :=
    ⟨hs,(mem_ball_zero_iff.mp hx).le.trans hr,(mem_ball_zero_iff.mp hy').le.trans hr⟩
  have hh := h.full hr hj x hx y hy' hxy
  rw [hj,hp.flip.spread_symm hn]
  rw [hj] at hh
  exact hh

#print axioms ValidPair.spread_symm
#print axioms Expansion.full
#print axioms Expansion.optical
end Helmholtz.Simple.Upper.Incoming.Boundary
end
