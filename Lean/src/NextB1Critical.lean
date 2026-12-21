import NextB1Along

/-! The only two common headings are the two endpoints of the
connecting ray. Endpoints below are considered modulo arclength. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Paper.Stationary (PairX Distinct gapRadius)
open Helmholtz.Paper.Stationary.Polar (arclength)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2800000

variable {n : Medium} {b r R t u : ℝ} {x y v : Plane} {Z : Orbit} {q : PairX} {s : Survey}

theorem through_ray (hb : 1 < b) (hd : SimpleDisc n b)
    (hx : ‖x‖ < b) (hy : ‖y‖ < b) (he : aim b n x t = aim b n y t) :
    let z := boundaryPoint b t
    let X := traceRay n z (aim b n x t)
    UnitRay b n z (aim b n x t) X ∧
    0 < distance n z x ∧ 0 < distance n z y ∧
    (X (distance n z x)).1 = x ∧ (X (distance n z y)).1 = y := by
  have hz := boundary_radius (zero_lt_one.trans hb) t
  have h₁ : ValidPair n b (boundaryPoint b t) x := ⟨hd,hz.le,hx.le⟩
  have h₂ : ValidPair n b (boundaryPoint b t) y := ⟨hd,hz.le,hy.le⟩
  have hx' : boundaryPoint b t ≠ x := fun he => hx.ne ((congrArg norm he.symm).trans hz)
  have hy' : boundaryPoint b t ≠ y := fun he => hy.ne ((congrArg norm he.symm).trans hz)
  refine ⟨h₁.axis_ray hx',h₁.positive hx',h₂.positive hy',
    congrArg Prod.fst (h₁.axis_path hx'),?_⟩
  change (traceRay n _ (aim b n x t) _).1 = y
  rw [he]
  exact congrArg Prod.fst (h₂.axis_path hy')

theorem UnitRay.through (h : UnitRay b n (boundaryPoint b t) v Z)
    (hb : 1 < b) {d a : ℝ} (hd : 0 < d)
    (hx : ‖(Z d).1‖ < b) (hy : ‖(Z a).1‖ < b) (he : (Z d).1 ≠ (Z a).1) :
    ∃ e, Adaptive.chord (arclength b) (endArc b n ((Z d).1,(Z a).1) e) t = 0 := by
  have hp := zero_lt_one.trans hb
  have hz := boundary_radius hp t
  have hh := h.base hb hz hd hx
  have hm := (marked_spec hp hz).2
  rcases lt_or_gt_of_ne (show d ≠ a from fun he' => he (by rw [he'])) with hl|hl
  · refine ⟨true,(chord_eq hp _ _).mpr ?_⟩
    simp only [endArc,side,if_true,(h.ahead hx.le hy.le hl).2,hh,hm]
  refine ⟨false,(chord_eq hp _ _).mpr ?_⟩
  simp only [endArc,side,Bool.false_eq_true,if_false,(h.behind hx.le hy.le hl).2,hh,hm]

theorem through_arc (hb : 1 < b) (hd : SimpleDisc n b)
    (hx : ‖x‖ < b) (hy : ‖y‖ < b) (hxy : x ≠ y)
    (he : aim b n x t = aim b n y t) :
    ∃ e, Adaptive.chord (arclength b) (endArc b n (x,y) e) t = 0 := by
  obtain ⟨h,hd,_,hx',hy'⟩ := through_ray hb hd hx hy he
  have hh := h.through hb hd (hx'.symm ▸ hx) (hy'.symm ▸ hy)
    (fun he => hxy (hx'.symm.trans (he.trans hy')))
  rwa [hx',hy'] at hh

theorem InteriorShot.back_base (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1) :
    let q := launchAt b n x v
    UnitRay b n (boundaryPoint b q.1) (entryVelocity b q) (actualFlow b n q) := by
  obtain ⟨hq,hx,he⟩ := h.launch hv
  have hf : flight n b (launchAt b n x v) := all_flights h.outer h.simple _ hq.2
  rw [position_eq] at hx
  refine ⟨h.simple,(congrArg norm hx).trans_le h.hit.2.le,?_,?_⟩
  · have hu := hf.start
    rw [position_eq] at hu
    exact hu
  rw [initialSpeed,hx,he,h.return_unit hv,n.exterior (hitPoint b n x v)
    (h.outer.le.trans_eq h.hit.2.symm),Real.sqrt_one,mul_one]

theorem InteriorShot.common (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1)
    (hy : ‖y‖ < b) (ht : 0 < t)
    (he : (actualFlow b n (launchAt b n x v) t).1 = y) :
    aim b n x (launchAt b n x v).1 = aim b n y (launchAt b n x v).1 :=
  (h.aim_launch hv).trans ((h.back_base hv).axis_at ht he hy.le).2.symm

theorem end_direction (hb : 1 < b) (hd : SimpleDisc n b)
    (hx : ‖x‖ < b) (hy : ‖y‖ < b) (he : x ≠ y) (e : Bool) :
    aim b n x (endArc b n (x,y) e) = aim b n y (endArc b n (x,y) e) := by
  have h : ValidPair n b x y := ⟨hd,hx.le,hy.le⟩
  have hstep := congrArg Prod.fst (h.axis_path he)
  have hv := h.axis_unit he
  have hh : InteriorShot b n x (axis n x y) := by
    refine ⟨hb,hd,hx,?_⟩
    intro hz
    rw [initialSpeed,hz,norm_zero,mul_zero] at hv
    exact zero_ne_one hv
  cases e
  · have ht := (hh.lt_iff (h.positive he)).mpr ((congrArg norm hstep).trans_lt hy)
    exact hh.common hv hy (sub_pos.mpr ht) ((hh.backward hv _).trans hstep)
  have hn : initialSpeed n x (-axis n x y) = 1 := by simpa [initialSpeed] using hv
  refine hh.negate.common hn hy (add_pos hh.negate.hit.1 (h.positive he)) ?_
  rw [hh.negate.forward hn,neg_neg]
  exact hstep

theorem InteriorShot.opposite (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1) :
    hitPoint b n x v ≠ hitPoint b n x (-v) := by
  have hn : initialSpeed n x (-v) = 1 := by simpa [initialSpeed] using hv
  have h₁ := h.axis_to hv h.hit.1 h.hit.2.le
  have h₂ := h.negate.axis_to hn h.negate.hit.1 h.negate.hit.2.le
  intro he
  have hh : v = -v := h₁.symm.trans ((congrArg (axis n x) he).trans h₂)
  have hz : (2:ℝ) • v = 0 := by
    rw [two_smul]
    exact (congrArg (fun u : Plane => v+u) hh).trans (add_neg_cancel v)
  exact h.nonzero ((smul_eq_zero.mp hz).resolve_left (by norm_num))

theorem end_separate (hb : 1 < b) (hd : SimpleDisc n b)
    (hx : ‖x‖ < b) (hy : ‖y‖ < b) (he : x ≠ y) (e : Bool) :
    Adaptive.chord (arclength b) (endArc b n (x,y) e) (endArc b n (x,y) (!e)) ≠ 0 := by
  have h : ValidPair n b x y := ⟨hd,hx.le,hy.le⟩
  have hv := h.axis_unit he
  have hh : InteriorShot b n x (axis n x y) := by
    refine ⟨hb,hd,hx,?_⟩
    intro hz
    rw [initialSpeed,hz,norm_zero,mul_zero] at hv
    exact zero_ne_one hv
  have hp := zero_lt_one.trans hb
  have h₁ := (marked_spec hp (show ‖hitPoint b n x (axis n x y)‖ = b from hh.hit.2)).2
  have h₂ := (marked_spec hp (show ‖hitPoint b n x (-axis n x y)‖ = b from hh.negate.hit.2)).2
  intro hc
  have hd' := (chord_eq hp _ _).mp hc
  cases e <;> simp [endArc,side,h₁,h₂] at hd'
  · exact hh.opposite hv hd'
  exact hh.opposite hv hd'.symm

#print axioms through_arc
#print axioms end_direction
#print axioms end_separate
end Helmholtz.Simple.Upper.Incoming.Boundary
end
