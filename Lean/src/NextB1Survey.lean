import NextB1Fan
import NextB3Heading

/-! The two endpoints are determined from the oriented connecting
geodesic, independently of which polar representation is later used. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (components)
open Helmholtz.Paper.Stationary (PairX Distinct gapRadius)
open Helmholtz.Paper.Stationary.Critical (Directions normalPart inward)
open Helmholtz.Paper.Stationary.Polar (entryVector Oriented)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2800000

variable {n : Medium} {b R t : ℝ} {s : Survey} {x y v : Plane}

def axis (n : Medium) (x y : Plane) := (distance n x y)⁻¹ • velocity n x y
def aim (b : ℝ) (n : Medium) : Directions := fun x s => axis n (boundaryPoint b s) x
def incidenceCos (b : ℝ) (n : Medium) (x : Plane) (s : ℝ) :=
  |normalPart b s (aim b n x s)|
def side (n : Medium) (q : PairX) (e : Bool) :=
  if e then -axis n q.1 q.2 else axis n q.1 q.2
def endArc (b : ℝ) (n : Medium) (q : PairX) (e : Bool) :=
  marked b (hitPoint b n q.1 (side n q e))

def guardCos (b : ℝ) (n : Medium) (x : Plane) (t : ℝ) :=
  (interior b).indicator (Function.uncurry (incidenceCos b n)) (x,t)

def guardEnd (b : ℝ) (n : Medium) (q : PairX) (e : Bool) :=
  (openSeparated b).indicator (fun p => endArc b n p e) q

theorem guardCos_eq (hx : ‖x‖ < b) : guardCos b n x t = incidenceCos b n x t :=
  indicator_of_mem (show (x,t) ∈ interior b from hx) _

theorem guardEnd_eq (hx : ‖x‖ < b) (hy : ‖y‖ < b) (he : x ≠ y) (e : Bool) :
    guardEnd b n (x,y) e = endArc b n (x,y) e :=
  indicator_of_mem (show (x,y) ∈ openSeparated b from ⟨hx,hy,he⟩) _

structure Physical (s : Survey) (R : ℝ) : Prop extends Aligned s R where
  cosine : s.cosine = guardCos s.b
  ends : s.endpoint = guardEnd s.b

def survey (γ c A δ : ℝ) (hγ : 0 < γ) (hc : 0 < c) (hδ : 0 < δ)
    (a₁ : Medium → Plane → ℝ → ℝ) : Survey where
  b := 1+γ
  D := 1+γ/2
  A := A
  c := c
  δ := δ
  hd := by linarith
  hb := by linarith
  hc := hc
  hδ := hδ
  j := localJ (1+3*γ)
  correct := a₁
  cosine := guardCos (1+γ)
  endpoint := guardEnd (1+γ)
  entry := entryAt (1+γ)
  center := centerAt (1+γ)

theorem survey_physical (γ c A δ : ℝ) (hγ : 0 < γ) (hc : 0 < c) (hδ : 0 < δ)
    (a₁ : Medium → Plane → ℝ → ℝ) :
    Physical (survey γ c A δ hγ hc hδ a₁) (1+3*γ) :=
  ⟨⟨by change 1+γ < 1+3*γ; linarith,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem ValidPair.axis_unit (h : ValidPair n b x y) (he : x ≠ y) :
    initialSpeed n x (axis n x y) = 1 := by
  have hp := h.positive he
  rw [axis,initialSpeed,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    mul_left_comm,show Real.sqrt (n.n x)*‖velocity n x y‖ = distance n x y from rfl,
    inv_mul_cancel₀ hp.ne']

theorem ValidPair.aim_unit (h : ValidPair n b x y) (he : x ≠ y) (hx : 1 ≤ ‖x‖) :
    ‖axis n x y‖ = 1 := by
  simpa only [initialSpeed,n.exterior x hx,Real.sqrt_one,one_mul] using h.axis_unit he

theorem ValidPair.axis_path (h : ValidPair n b x y) (he : x ≠ y) :
    traceRay n x (axis n x y) (distance n x y) =
      (y,(distance n x y)⁻¹ • (link n x y 1).2) := by
  rw [axis,traceRay_unique h.simple.2.1 (scale_orbit h.sol (distance n x y)⁻¹),
    rescaleOrbit,inv_mul_cancel₀ (h.positive he).ne',h.connected.2]

theorem InteriorShot.axis_to (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1)
    (ht : 0 < t) (hy : ‖(traceRay n x v t).1‖ ≤ b) :
    axis n x (traceRay n x v t).1 = v := by
  have hp : ValidPair n b x (traceRay n x v t).1 := ⟨h.simple,h.inner.le,hy⟩
  have hz := hp.eq (scale_orbit h.sol t) (by simp [rescaleOrbit])
  have hw : velocity n x (traceRay n x v t).1 = t • v := by
    rw [velocity,hz,rescaleOrbit,mul_zero,h.sol.1]
  have hd : distance n x (traceRay n x v t).1 = t := by
    rw [distance,initialSpeed,hw,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_left_comm,
      show Real.sqrt (n.n x) * ‖v‖ = 1 from hv,mul_one]
  rw [axis,hw,hd,inv_smul_smul₀ ht.ne']

theorem InteriorShot.aim_launch (h : InteriorShot b n x v) (hv : initialSpeed n x v = 1) :
    aim b n x (launchAt b n x v).1 = entryVelocity b (launchAt b n x v) := by
  obtain ⟨_,hx,he⟩ := h.launch hv
  rw [position_eq] at hx
  rw [aim,hx,he,axis,h.valid.symmetric.symm,h.length hv]
  rfl

theorem entry_cosine (hb : 1 < b) (hd : SimpleDisc n b) (hx : ‖x‖ < b) (θ : ℝ) :
    let q := entryAt b n x θ
    incidenceCos b n x q.1 =
      |inner ℝ (entryVector n (actualFlow b) q) (Paper.Stationary.Polar.radial b q)| := by
  let q := entryAt b n x θ
  have hh := orientedShot hb hd hx false θ
  have hf : flight n b q := all_flights hb hd _ (entry_state hb hd hx θ).1.2
  have he : entryVector n (actualFlow b) q = entryVelocity b q := by
    rw [entryVector,(components hf.start 0).1.hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ici (0:ℝ)),hf.start.1]
  have ha : aim b n x q.1 = entryVelocity b q := by
    rw [show q = launchAt b n x (-opticalV n x θ) from entryAt_val hx]
    exact hh.aim_launch (orientedV_unit n x false θ)
  have hi : inward b q.1 = -Paper.Stationary.Polar.radial b q := by
    rw [inward,← quarter_eq,Paper.Stationary.Polar.radial,Paper.WKB.quarter_twice]
  change incidenceCos b n x q.1 = |inner ℝ (entryVector n (actualFlow b) q) _|
  rw [incidenceCos,normalPart,ha,he,hi,inner_neg_right,abs_neg]

theorem through_end (hb : 1 < b) (hd : SimpleDisc n b) (hx : ‖x‖ < b)
    (θ : ℝ) (e : Bool) (ht : 0 < t)
    (hy : ‖point n (actualFlow b) (entryAt b n) (centerAt b n) x θ e t‖ ≤ b) :
    endArc b n (x,point n (actualFlow b) (entryAt b n) (centerAt b n) x θ e t) e =
      (entryAt b n x θ).1 := by
  rw [actual_position hb hd hx] at hy ⊢
  have ha := (orientedShot hb hd hx e θ).axis_to (orientedV_unit n x e θ) ht hy
  rw [entryAt_val hx]
  simp only [endArc,side,ha,launchAt]
  cases e <;> simp [orientedV]

theorem Physical.orientation (h : Physical s R) (hd : SimpleDisc n s.b) :
    Oriented (s.model n) n s.b (actualFlow s.b) (actualExit s.b) (s.entry n) (s.center n) := by
  have hb := s.hd.trans s.hb
  rw [h.entry,h.center]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    refine Eventually.of_forall fun θ => ?_
    change s.cosine n x _ = _
    rw [h.cosine,guardCos_eq ((mem_ball_zero_iff.mp hx).trans hb)]
    exact entry_cosine hb hd ((mem_ball_zero_iff.mp hx).trans hb) θ
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx e
  refine Eventually.of_forall fun θ => ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro y hy
  change s.endpoint n (x,y) e = _
  have hx' := (mem_ball_zero_iff.mp hx).trans hb
  have hy' := (mem_ball_zero_iff.mp hy).trans hb
  have he : x ≠ y := by
    have hz := (orientedShot hb hd hx' e θ).nonconstant ht.1
    dsimp only [y] at hy' ⊢
    rw [actual_position hb hd hx'] at hy' ⊢
    exact hz hy'.le
  rw [h.ends,guardEnd_eq hx' hy' he]
  exact through_end hb hd ((mem_ball_zero_iff.mp hx).trans hb) θ e ht.1
    ((mem_ball_zero_iff.mp hy).trans hb).le

#print axioms survey_physical
#print axioms Physical.orientation
end Helmholtz.Simple.Upper.Incoming.Boundary
end
