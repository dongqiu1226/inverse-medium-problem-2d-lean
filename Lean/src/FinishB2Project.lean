import FinishB2Estimates

/-! Project from the Banach-valued orbit back to the two physical
cylinder fields. The arclength derivative is evaluated before
taking the supremum over the compact interval. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
open Helmholtz.Data (Medium energyError Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Interfaces.RayForms.OpticalPath (Path liftPhase)
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Body →L[ℝ] E} {r : Trace} {C U V u t : ℝ} {G : Point → E}

def location (t : I) : Body →L[ℝ] Plane :=
  let Z := ContinuousLinearMap.snd ℝ Plane (Path × C(I,ℝ))
  let W := (ContinuousLinearMap.fst ℝ Path C(I,ℝ)).comp Z
  (ContinuousLinearMap.fst ℝ Plane Plane).comp ((ContinuousMap.evalCLM ℝ t).comp W)

def scalar (t : I) : Body →L[ℝ] ℝ :=
  let Z := ContinuousLinearMap.snd ℝ Plane (Path × C(I,ℝ))
  (ContinuousMap.evalCLM ℝ t).comp ((ContinuousLinearMap.snd ℝ Path C(I,ℝ)).comp Z)

theorem location_le (t : I) (y : Body) : ‖location t y‖ ≤ ‖y‖ := by
  have h : ‖location t y‖ ≤ ‖y.2.1 t‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  apply (h.trans (y.2.1.norm_coe_le_norm _)).trans
  change ‖y.2.1‖ ≤ max ‖y.1‖ (max ‖y.2.1‖ ‖y.2.2‖)
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem scalar_le (t : I) (y : Body) : ‖scalar t y‖ ≤ ‖y‖ := by
  apply (y.2.2.norm_coe_le_norm t).trans
  change ‖y.2.2‖ ≤ max ‖y.1‖ (max ‖y.2.1‖ ‖y.2.2‖)
  exact (le_max_right _ _).trans (le_max_right _ _)

def sectionAt (r : Trace) (j : PartE) (x : Study) :=
  match j with
  | .value => r x
  | .left => shiftAt r (Variation.axis .left) x
  | .right => shiftAt r (Variation.axis .right) x

theorem section_eq (hG : ContDiff ℝ 1 G) (hr : ContDiff ℝ 3 r)
    (he : ∀ z : EndsE, G (z,t) = A (r (u,z))) (j : PartE) (z : EndsE) :
    shape G j (z,t) = A (sectionAt r j (u,z)) := by
  have ha := (hG.differentiable one_ne_zero (z,t)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) z t)
  have hb := A.hasFDerivAt.comp z ((hr.differentiable (by norm_num) (u,z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) u z))
  have hd : ∀ h : EndsE, fderiv ℝ G (z,t) (h,0) = A (shiftAt r h (u,z)) := by
    intro h
    exact congrArg (fun F : EndsE →L[ℝ] E => F h)
      (ha.unique (hb.congr_of_eventuallyEq (Eventually.of_forall he)))
  cases j
  · exact he z
  · exact hd _
  exact hd _

namespace Drift
variable (h : Drift r C U V) (ha : ∀ y, ‖A y‖ ≤ ‖y‖)

include h ha

theorem section_bound (hu : u ∈ Icc (0:ℝ) 1) (j : PartE) (z : EndsE) :
    ‖A (sectionAt r j (u,z))‖ ≤ C := by
  apply (ha _).trans
  cases j
  · exact h.size _ hu z
  · exact h.shift _ hu z _ (by simp [Variation.axis,Prod.norm_def])
  exact h.shift _ hu z _ (by simp [Variation.axis,Prod.norm_def])

theorem value_varies (hr : ContDiff ℝ 3 r) (z : EndsE) :
    Varies (fun u => A (r (u,z))) (C*U) := by
  intro u hu
  have hd := A.hasFDerivAt.comp_hasDerivAt u (change_deriv hr u z)
  refine ⟨hd.differentiableAt,?_⟩
  rw [show deriv (fun w => A (r (w,z))) u = _ from hd.deriv]
  exact (ha _).trans (h.change _ hu z)

theorem shift_varies (hr : ContDiff ℝ 3 r) (z v : EndsE) (hv : ‖v‖ ≤ 1) :
    Varies (fun u => A (shiftAt r v (u,z))) (C*V) := by
  intro u hu
  have hd := A.hasFDerivAt.comp_hasDerivAt u (time_cross hr u z v)
  refine ⟨hd.differentiableAt,?_⟩
  rw [show deriv (fun w => A (shiftAt r v (w,z))) u = _ from hd.deriv]
  exact (ha _).trans (h.mixed _ hu z v hv)

theorem section_varies (hr : ContDiff ℝ 3 r) (hUV : U ≤ V) (j : PartE) (z : EndsE) :
    Varies (fun u => A (sectionAt r j (u,z))) (C*V) := by
  cases j
  · intro u hu
    obtain ⟨a,b⟩ := h.value_varies ha hr z u hu
    exact ⟨a,b.trans (mul_le_mul_of_nonneg_left hUV (zero_le_one.trans h.one))⟩
  · exact h.shift_varies ha hr z _ (by simp [Variation.axis,Prod.norm_def])
  exact h.shift_varies ha hr z _ (by simp [Variation.axis,Prod.norm_def])
end Drift

namespace Chord
variable {s : Survey} {R : ℝ} {a b : Medium} {«σ» : Stock R} (l : Chord «σ» a b)

theorem location_eq (hr : s.b < R) (u : ℝ) (t : I) (z : EndsE) :
    ((l.segment hr).track u).P (z,t.val) = location t (l.orbit s (u,z)) := by
  have he := joined_actual (l.valid u).simple (B_open (s.hd.trans s.hb) hr z) t
  exact (congrArg Prod.fst he).symm

theorem scalar_eq (hr : s.b < R) (u : ℝ) (t : I) (z : EndsE) :
    ((l.segment hr).track u).W (z,t.val) = scalar t (l.orbit s (u,z)) := by
  let n := l.medium u
  let q := B s.b z
  have he := joined_actual (l.valid u).simple (B_open (s.hd.trans s.hb) hr z) t
  change clock (s.hd.trans s.hb) (arcs s.b n) z / n.n (tube (arcs s.b n) (z,t.val)) =
    speed s (vel n q) / «σ».floor.value (l.coeff u) (joined (l.valid u).simple q t).1
  have ha : «σ».floor.value (l.coeff u) = n.n := (l.valid u).agree
  rw [clock,(l.valid u).disk.velocity (s.hd.trans s.hb) hr,ha]
  unfold q
  rw [he] <;> rfl

theorem location_shape (hr : s.b < R) (u : ℝ) (j : PartE) (t : I) (z : EndsE) :
    shape ((l.segment hr).track u).P j (z,t.val) = location t (sectionAt (l.orbit s) j (u,z)) :=
  section_eq ((l.segment hr).track u).position (l.orbit_smooth hr) (l.location_eq hr u t) j z

theorem scalar_shape (hr : s.b < R) (u : ℝ) (j : PartE) (t : I) (z : EndsE) :
    shape ((l.segment hr).track u).W j (z,t.val) = scalar t (sectionAt (l.orbit s) j (u,z)) :=
  section_eq ((l.segment hr).track u).density (l.orbit_smooth hr) (l.scalar_eq hr u t) j z

theorem differential (hr : s.b < R)
    (h : Drift (l.orbit s) C (firstJet (perturbE a b)) (secondJet (perturbE a b))) :
    Differential (l.segment hr) C := by
  have hs := l.orbit_smooth hr
  constructor
  · intro u hu
    refine ⟨h.one,?_,?_⟩
    · intro z t ht j
      rw [l.scalar_shape hr u j ⟨t,ht⟩ z,← Real.norm_eq_abs]
      exact h.section_bound (scalar_le _) hu j z
    intro z t ht j _
    rw [l.location_shape hr u j ⟨t,ht⟩ z]
    exact h.section_bound (location_le _) hu j z
  · intro z t ht
    have he : (fun u => ((l.segment hr).track u).P (z,t)) =
        fun u => location ⟨t,ht⟩ (l.orbit s (u,z)) :=
      funext fun u => l.location_eq hr u ⟨t,ht⟩ z
    rw [he]
    exact h.value_varies (location_le _) hs z
  · intro z t ht j
    have he : (fun u => shape ((l.segment hr).track u).W j (z,t)) =
        fun u => scalar ⟨t,ht⟩ (sectionAt (l.orbit s) j (u,z)) :=
      funext fun u => l.scalar_shape hr u j ⟨t,ht⟩ z
    rw [he]
    exact h.section_varies (scalar_le _) hs (le_max_left _ _) j z
  intro z t ht j _
  have he : (fun u => shape ((l.segment hr).track u).P j (z,t)) =
      fun u => location ⟨t,ht⟩ (sectionAt (l.orbit s) j (u,z)) :=
    funext fun u => l.location_shape hr u j ⟨t,ht⟩ z
  rw [he]
  exact h.section_varies (location_le _) hs (le_max_left _ _) j z
end Chord

#print axioms Chord.differential
end Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
end
