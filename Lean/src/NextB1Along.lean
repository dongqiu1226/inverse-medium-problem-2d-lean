import NextB1Heading

/-! Recover affine endpoint velocity, length and orientation for any
unit ray and any ordered pair of its points. This includes a reversed
segment and the end of either half ray. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (solution components metric_speed)
open Helmholtz.Paper.Stationary (PairX Distinct gapRadius)
open Helmholtz.Paper.Stationary.Polar (arclength)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2800000

variable {n : Medium} {b t u : ℝ} {x y v : Plane} {Z : Orbit}

theorem chord_eq (hb : 0 < b) (s t : ℝ) :
    Adaptive.chord (arclength b) s t = 0 ↔ boundaryPoint b s = boundaryPoint b t := by
  have hz : (t-s)*π/arclength b = (t-s)/(2*b) := by
    unfold arclength
    field_simp [Real.pi_ne_zero,hb.ne']
  have hh := Rigidity.chord_square b s t
  rw [Adaptive.chord,hz,abs_eq_zero]
  constructor
  · intro he
    rw [he,mul_zero] at hh
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖boundaryPoint b t -
      boundaryPoint b s‖ = 0))).symm
  intro he
  rw [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hh.symm)).resolve_left (by positivity)

structure UnitRay (b : ℝ) (n : Medium) (x v : Plane) (Z : Orbit) : Prop where
  simple : SimpleDisc n b
  start : ‖x‖ ≤ b
  sol : solution n x v Z
  unit : initialSpeed n x v = 1

theorem UnitRay.state (h : UnitRay b n x v Z) (t : ℝ) :
    initialSpeed n (Z t).1 (Z t).2 = 1 := by
  have he := congrArg Real.sqrt
    (metric_speed (h.simple.2.1.differentiable (by norm_num)) h.sol t)
  rw [Real.sqrt_mul (n.pos _).le,Real.sqrt_mul (n.pos x).le,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at he
  exact he.trans h.unit

theorem UnitRay.shift (h : UnitRay b n x v Z) (ht : ‖(Z t).1‖ ≤ b) :
    UnitRay b n (Z t).1 (Z t).2 (translate Z t) :=
  ⟨h.simple,ht,translate_sol h.sol t,h.state t⟩

theorem UnitRay.flip (h : UnitRay b n x v Z) :
    UnitRay b n x (-v) (rescaleOrbit (-1) Z) :=
  ⟨h.simple,h.start,by simpa using scale_orbit h.sol (-1),
    by simpa [initialSpeed] using h.unit⟩

theorem UnitRay.link_at (h : UnitRay b n x v Z) (hy : (Z t).1 = y) (hy' : ‖y‖ ≤ b) :
    link n x y = rescaleOrbit t Z :=
  (show ValidPair n b x y from ⟨h.simple,h.start,hy'⟩).eq (scale_orbit h.sol t)
    (by simpa only [rescaleOrbit,mul_one] using hy)

theorem UnitRay.axis_at (h : UnitRay b n x v Z) (ht : 0 < t)
    (hy : (Z t).1 = y) (hy' : ‖y‖ ≤ b) :
    distance n x y = t ∧ axis n x y = v := by
  have hv : velocity n x y = t • v := by
    rw [velocity,h.link_at hy hy',rescaleOrbit,mul_zero,h.sol.1]
  have hd : distance n x y = t := by
    rw [distance,initialSpeed,hv,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
      mul_left_comm,show Real.sqrt (n.n x) * ‖v‖ = 1 from h.unit,mul_one]
  exact ⟨hd,by rw [axis,hd,hv,inv_smul_smul₀ ht.ne']⟩

theorem UnitRay.ahead (h : UnitRay b n x v Z) (ht : ‖(Z t).1‖ ≤ b)
    (hu : ‖(Z u).1‖ ≤ b) (hl : t < u) :
    distance n (Z t).1 (Z u).1 = u-t ∧ axis n (Z t).1 (Z u).1 = (Z t).2 :=
  (h.shift ht).axis_at (sub_pos.mpr hl) (by rw [translate,show t+(u-t)=u by ring]) hu

theorem UnitRay.behind (h : UnitRay b n x v Z) (ht : ‖(Z t).1‖ ≤ b)
    (hu : ‖(Z u).1‖ ≤ b) (hl : u < t) :
    distance n (Z t).1 (Z u).1 = t-u ∧ axis n (Z t).1 (Z u).1 = -(Z t).2 :=
  (h.shift ht).flip.axis_at (sub_pos.mpr hl)
    (by rw [rescaleOrbit,translate,show t + -1*(t-u) = u by ring]) hu

theorem UnitRay.base (h : UnitRay b n x v Z) (hb : 1 < b) (hx : ‖x‖ = b)
    (ht : 0 < t) (hi : ‖(Z t).1‖ < b) :
    hitPoint b n (Z t).1 (-(Z t).2) = x := by
  have hz := (h.shift hi.le).flip
  have hn : -(Z t).2 ≠ 0 := by
    intro he
    have hu := hz.unit
    rw [he,initialSpeed,norm_zero,mul_zero] at hu
    exact zero_ne_one hu
  have hp : InteriorShot b n (Z t).1 (-(Z t).2) := ⟨hb,h.simple,hi,hn⟩
  have heq : (traceRay n (Z t).1 (-(Z t).2) t).1 = x := by
    rw [traceRay_unique h.simple.2.1 hz.sol,rescaleOrbit,translate,
      show t + -1*t = 0 by ring,h.sol.1]
  have he := (congrArg norm heq).trans hx
  have hh : exitAt b n (Z t).1 (-(Z t).2) = t :=
    le_antisymm (le_of_not_gt (fun hm => (hp.before ht hm).ne he))
      (le_of_not_gt (fun hm => (hp.after hm).ne he.symm))
  rw [hitPoint,hh,heq]

theorem ValidPair.axis_ray (h : ValidPair n b x y) (he : x ≠ y) :
    UnitRay b n x (axis n x y) (traceRay n x (axis n x y)) := by
  have hs := scale_orbit h.sol (distance n x y)⁻¹
  refine ⟨h.simple,h.left,?_,h.axis_unit he⟩
  rw [traceRay_unique h.simple.2.1 (show solution n x (axis n x y) _ from hs)]
  exact hs

#print axioms UnitRay.ahead
#print axioms UnitRay.behind
#print axioms UnitRay.base
end Helmholtz.Simple.Upper.Incoming.Boundary
end
