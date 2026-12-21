import NextB1FlightMeas

/-! Interior launch. A positive radial crossing exists by nontrapping,
is the only such crossing by simplicity, and has strict inequalities on
both sides. This gives continuity without choosing an implicit root. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution components)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2400000

variable {S : Set Medium} {n : Medium} {b t u : ℝ} {x v : Plane} {Z : Orbit}

open Classical in
def traceRay (n : Medium) (x v : Plane) : Orbit :=
  if h : ∃ Z, solution n x v Z then h.choose else 0

open Classical in
def exitAt (b : ℝ) (n : Medium) (x v : Plane) : ℝ :=
  if h : ∃ t : ℝ, 0 < t ∧ ‖(traceRay n x v t).1‖ = b then h.choose else 0

theorem traceRay_unique (hn : ContDiff ℝ 2 n.n) (hz : solution n x v Z) :
    traceRay n x v = Z := by
  have he : ∃ W, solution n x v W := ⟨Z,hz⟩
  rw [traceRay,dif_pos he]
  exact phase_uniqueness hn he.choose_spec.2 hz.2 (he.choose_spec.1.trans hz.1.symm)

structure InteriorShot (b : ℝ) (n : Medium) (x v : Plane) : Prop where
  outer : 1 < b
  simple : SimpleDisc n b
  inner : ‖x‖ < b
  nonzero : v ≠ 0

theorem InteriorShot.sol (h : InteriorShot b n x v) :
    solution n x v (traceRay n x v) := by
  obtain ⟨F,_,hf,_⟩ := h.simple.2.2 x (mem_closedBall_zero_iff.mpr h.inner.le)
  rw [traceRay_unique h.simple.2.1 (hf v).1]
  exact (hf v).1

theorem InteriorShot.hit (h : InteriorShot b n x v) :
    0 < exitAt b n x v ∧ ‖(traceRay n x v (exitAt b n x v)).1‖ = b := by
  let Z := traceRay n x v
  obtain ⟨F,_,hf,he,_⟩ := h.simple.2.2 x (mem_closedBall_zero_iff.mpr h.inner.le)
  obtain ⟨T,hT,hout⟩ := he v h.nonzero
  rw [← (hf v).2.1 _ h.sol] at hout
  have hc : Continuous (fun s => ‖(Z s).1‖) :=
    (continuous_iff_continuousAt.mpr fun s => (components h.sol s).1.continuousAt).norm
  have hzero : ‖(Z 0).1‖ < b := by rw [show Z 0 = _ from h.sol.1]; exact h.inner
  obtain ⟨s,hs,hb⟩ := intermediate_value_Icc hT.le hc.continuousOn
    (show b ∈ Icc ‖(Z 0).1‖ ‖(Z T).1‖ from ⟨hzero.le,hout.le⟩)
  have hpos := hs.1.lt_of_ne (fun he => hzero.ne (he.symm ▸ hb))
  have ha : ∃ s : ℝ, 0 < s ∧ ‖(Z s).1‖ = b := ⟨s,hpos,hb⟩
  rw [exitAt,dif_pos ha]
  exact ha.choose_spec

theorem InteriorShot.strict (h : InteriorShot b n x v)
    (hu : 0 < u) (he : ‖(traceRay n x v u).1‖ = b)
    (ht : 0 < t) (hlt : t < u) : ‖(traceRay n x v t).1‖ < b := by
  let Z := traceRay n x v
  let y := (Z u).1
  have hv : ValidPair n b x y := ⟨h.simple,h.inner.le,he.le⟩
  have hxy : x ≠ y := fun hh => h.inner.ne ((congrArg norm hh).trans he)
  have hh := hv.strict h.outer hxy (show t/u ∈ Ioo (0:ℝ) 1 from
    ⟨div_pos ht hu,(div_lt_one hu).mpr hlt⟩)
  rw [path,hv.eq (scale_orbit h.sol u) (by simp [rescaleOrbit,y,Z]),
    rescaleOrbit,mul_div_cancel₀ _ hu.ne'] at hh
  exact hh

theorem InteriorShot.before (h : InteriorShot b n x v)
    (ht : 0 < t) (hlt : t < exitAt b n x v) : ‖(traceRay n x v t).1‖ < b :=
  h.strict h.hit.1 h.hit.2 ht hlt

theorem InteriorShot.after (h : InteriorShot b n x v)
    (hlt : exitAt b n x v < t) : b < ‖(traceRay n x v t).1‖ := by
  have hp := h.hit.1
  have hx := beyond h.outer h.simple.2.1 (scale_orbit h.sol (exitAt b n x v))
    h.inner.le (by simpa [rescaleOrbit] using h.hit.2) ((one_lt_div hp).mpr hlt)
  rw [rescaleOrbit,mul_div_cancel₀ _ hp.ne'] at hx
  exact hx.lt_of_ne fun he => (h.strict (hp.trans hlt) he.symm hp hlt).ne h.hit.2

theorem InteriorShot.lt_iff (h : InteriorShot b n x v) (ht : 0 < t) :
    t < exitAt b n x v ↔ ‖(traceRay n x v t).1‖ < b := by
  refine ⟨h.before ht,fun he => ?_⟩
  by_contra! hl
  rcases hl.eq_or_lt with heq|hh
  · rw [← heq,h.hit.2] at he
    exact lt_irrefl _ he
  exact he.not_ge (h.after hh).le

theorem InteriorShot.gt_iff (h : InteriorShot b n x v) (ht : 0 < t) :
    exitAt b n x v < t ↔ b < ‖(traceRay n x v t).1‖ := by
  refine ⟨h.after,fun he => ?_⟩
  by_contra! hl
  rcases hl.eq_or_lt with heq|hh
  · rw [heq,h.hit.2] at he
    exact lt_irrefl _ he
  exact he.not_ge (h.before ht hh).le

#print axioms InteriorShot.hit
#print axioms InteriorShot.after
end Helmholtz.Simple.Upper.Incoming.Boundary
end
