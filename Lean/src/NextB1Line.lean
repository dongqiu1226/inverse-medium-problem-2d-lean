import NextB1FromInside

/-! Recover both halves of an oriented interior geodesic with a single
incoming parameter and a single center time. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (solution)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2400000

variable {n : Medium} {b u : ℝ} {x v : Plane} {Z : Orbit} {θ : ℝ}

theorem InteriorShot.negate (h : InteriorShot b n x v) : InteriorShot b n x (-v) :=
  ⟨h.outer,h.simple,h.inner,neg_ne_zero.mpr h.nonzero⟩

theorem InteriorShot.forward (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1)
    (u : ℝ) : actualFlow b n (launchAt b n x v) (exitAt b n x v+u) =
      traceRay n x (-v) u := by
  have hf : flight n b (launchAt b n x v) :=
    all_flights h.outer h.simple _ (h.launch hv).1.2
  have hz := translate_sol hf.start (exitAt b n x v)
  rw [h.relaunch_state hv] at hz
  exact congrFun (traceRay_unique h.simple.2.1 hz).symm u

theorem InteriorShot.backward (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1)
    (u : ℝ) : (actualFlow b n (launchAt b n x v) (exitAt b n x v-u)).1 =
      (traceRay n x v u).1 := by
  rw [h.relaunch hv,rescaleOrbit,translate,show exitAt b n x v + -1 * (exitAt b n x v-u) = u by ring]

theorem InteriorShot.total (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1) :
    actualExit b n (launchAt b n x v) = exitAt b n x v + exitAt b n x (-v) := by
  let q := launchAt b n x v
  let T := actualExit b n q
  let m := exitAt b n x v
  let d := exitAt b n x (-v)
  have hf : flight n b q := all_flights h.outer h.simple _ (h.launch hv).1.2
  have hp : 0 < T := hf.positive
  have ht : ‖(actualFlow b n q T).1‖ = b := hf.2.2.1
  have hm : m < T := by
    by_contra! hl
    rcases hl.eq_or_lt with he|he
    · rw [he] at ht
      exact h.inner.ne (by simpa only [q,m,h.relaunch_state hv] using ht)
    have hh := h.before (sub_pos.mpr he) (sub_lt_self m hp)
    rw [← h.backward hv,show exitAt b n x v-(m-T) = T from sub_sub_cancel _ _] at hh
    exact hh.ne ht
  change T = m+d
  apply le_antisymm
  · by_contra! hl
    have hh := hf.2.2.2.1 (m+d) ⟨add_pos h.hit.1 h.negate.hit.1,hl⟩
    change ‖(actualFlow b n (launchAt b n x v) (exitAt b n x v+d)).1‖ < b at hh
    rw [h.forward hv] at hh
    exact hh.ne h.negate.hit.2
  by_contra! hl
  have hh := h.negate.before (sub_pos.mpr hm) (show T-m < d by linarith)
  rw [← h.forward hv,show exitAt b n x v+(T-m) = T by dsimp [m]; ring] at hh
  exact hh.ne ht

def opticalV (n : Medium) (x : Plane) (θ : ℝ) :=
  (Real.sqrt (n.n x))⁻¹ • radial θ

theorem opticalV_unit (n : Medium) (x : Plane) (θ : ℝ) :
    initialSpeed n x (opticalV n x θ) = 1 := by
  have hh := Real.sqrt_pos.mpr (n.pos x)
  rw [initialSpeed,opticalV,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
    radial_unit,mul_one,mul_inv_cancel₀ hh.ne']

theorem opticalV_ne (n : Medium) (x : Plane) (θ : ℝ) : opticalV n x θ ≠ 0 := by
  intro he
  have hh := opticalV_unit n x θ
  rw [he,initialSpeed,norm_zero,mul_zero] at hh
  exact zero_ne_one hh

def orientedV (n : Medium) (x : Plane) (e : Bool) (θ : ℝ) :=
  if e then opticalV n x θ else -opticalV n x θ

theorem orientedV_unit (n : Medium) (x : Plane) (e : Bool) (θ : ℝ) :
    initialSpeed n x (orientedV n x e θ) = 1 := by
  cases e <;> simpa [orientedV,initialSpeed] using opticalV_unit n x θ

theorem orientedShot (hb : 1 < b) (hd : SimpleDisc n b) (hx : ‖x‖ < b)
    (e : Bool) (θ : ℝ) : InteriorShot b n x (orientedV n x e θ) := by
  refine ⟨hb,hd,hx,?_⟩
  cases e <;> simp [orientedV,opticalV_ne]

def interior (b : ℝ) : Set (Plane × ℝ) := {p | ‖p.1‖ < b}

def entryAt (b : ℝ) (n : Medium) : Entry := fun x θ =>
  (interior b).indicator (fun p => launchAt b n p.1 (-opticalV n p.1 p.2)) (x,θ)

def centerAt (b : ℝ) (n : Medium) : Center := fun x θ =>
  (interior b).indicator (fun p => exitAt b n p.1 (-opticalV n p.1 p.2)) (x,θ)

theorem entryAt_val (hx : ‖x‖ < b) : entryAt b n x θ = launchAt b n x (-opticalV n x θ) :=
  indicator_of_mem (show (x,θ) ∈ interior b from hx) _

theorem centerAt_val (hx : ‖x‖ < b) : centerAt b n x θ = exitAt b n x (-opticalV n x θ) :=
  indicator_of_mem (show (x,θ) ∈ interior b from hx) _

theorem actual_duration (hb : 1 < b) (hd : SimpleDisc n b) (hx : ‖x‖ < b)
    (e : Bool) (θ : ℝ) :
    duration n (actualExit b) (entryAt b n) (centerAt b n) x θ e =
      exitAt b n x (orientedV n x e θ) := by
  have hh := orientedShot hb hd hx false θ
  have he := hh.total (orientedV_unit n x false θ)
  simp only [orientedV,Bool.false_eq_true,if_false,neg_neg] at he
  cases e <;> simp [duration,entryAt_val hx,centerAt_val hx,orientedV,he]

theorem actual_position (hb : 1 < b) (hd : SimpleDisc n b) (hx : ‖x‖ < b)
    (e : Bool) (θ u : ℝ) :
    point n (actualFlow b) (entryAt b n) (centerAt b n) x θ e u =
      (traceRay n x (orientedV n x e θ) u).1 := by
  have hh := orientedShot hb hd hx false θ
  rw [point,alongTime,entryAt_val hx,centerAt_val hx]
  cases e
  · exact hh.backward (orientedV_unit n x false θ) u
  simpa [orientedV] using congrArg Prod.fst (hh.forward (orientedV_unit n x false θ) u)

#print axioms InteriorShot.total
#print axioms actual_duration
#print axioms actual_position
end Helmholtz.Simple.Upper.Incoming.Boundary
end
