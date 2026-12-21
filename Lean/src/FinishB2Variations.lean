import FinishB2Budget
import GeCriticalEntry

/-! Variation of the BVP with its endpoints and its coefficient.
Differentiate the already factored equation for the coefficient
variation along the endpoint direction. Schwarz symmetry is used
only for the joint C³ solution on the real parameter line. -/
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
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1536
attribute [local instance] modelGroup modelSpace
local instance : NormedAddCommGroup Body := inferInstance
local instance : NormedSpace ℝ Body := inferInstance
local instance : NormedAddCommGroup Stream := inferInstance
local instance : NormedSpace ℝ Stream := inferInstance
local instance : NormedAddCommGroup Node := inferInstance
local instance : NormedSpace ℝ Node := inferInstance
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open Helmholtz.Simple.Rigidity (arc_derivative arcTangent)
open Helmholtz.Paper.Stationary.Critical (tangent_unit)

abbrev Study := ℝ × EndsE
abbrev Trace := Study → Body

def changeAt (r : Trace) (x : Study) := fderiv ℝ r x (1,0)
def shiftAt (r : Trace) (h : EndsE) (x : Study) := fderiv ℝ r x (0,h)
def crossAt (r : Trace) (h : EndsE) (x : Study) :=
  fderiv ℝ (fderiv ℝ r) x (0,h) (1,0)
def step (z h : EndsE) (x : ℝ) := z + x • h

variable {r : Trace} {s : Survey} {R : ℝ} {a b : Medium} {«σ» : Stock R}
    {t : ℝ} {z h : EndsE}

theorem move (z h : EndsE) : HasDerivAt (step z h) h 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const h).const_add z

@[simp] theorem base (z h : EndsE) : step z h 0 = z := by simp [step]

theorem change_deriv (hr : ContDiff ℝ 3 r) (t : ℝ) (z : EndsE) :
    HasDerivAt (fun u => r (u,z)) (changeAt r (t,z)) t :=
  (hr.differentiable (by norm_num) (t,z)).hasFDerivAt.comp_hasDerivAt (f := fun u => (u,z)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))

theorem shift_deriv (hr : ContDiff ℝ 3 r) (t : ℝ) (z h : EndsE) :
    HasDerivAt (fun u => r (t,step z h u)) (shiftAt r h (t,z)) 0 :=
  (hr.differentiable (by norm_num) (t,z)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 t).prodMk (move z h)) (by simp)

theorem time_cross (hr : ContDiff ℝ 3 r) (t : ℝ) (z h : EndsE) :
    HasDerivAt (fun u => shiftAt r h (u,z)) (crossAt r h (t,z)) t := by
  have hd : Differentiable ℝ (fderiv ℝ r) :=
    (hr.fderiv_right (m:=2) (by norm_num)).differentiable (by norm_num)
  have hh := ((hd (t,z)).hasFDerivAt.comp_hasDerivAt (f := fun u => (u,z)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).clm_apply
      (hasDerivAt_const t ((0,h) : Study))
  simp only [map_zero,add_zero,zero_add] at hh
  rw [crossAt,(hr.contDiffAt (x:=(t,z))).isSymmSndFDerivAt (by norm_num) (0,h) (1,0)]
  exact hh

theorem spatial_cross (hr : ContDiff ℝ 3 r) (t : ℝ) (z h : EndsE) :
    HasDerivAt (fun u => changeAt r (t,step z h u)) (crossAt r h (t,z)) 0 := by
  have hd : Differentiable ℝ (fderiv ℝ r) :=
    (hr.fderiv_right (m:=2) (by norm_num)).differentiable (by norm_num)
  have hh := ((hd (t,z)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 t).prodMk (move z h)) (by simp)).clm_apply
      (hasDerivAt_const 0 ((1,0) : Study))
  simp only [map_zero,add_zero,zero_add] at hh
  exact hh

def arcSpeed (s : Survey) (z h : EndsE) : Joint :=
  (h.1 • arcTangent s.b z.1,h.2 • arcTangent s.b z.2)

theorem input_deriv (s : Survey) (z h : EndsE) :
    HasDerivAt (fun u => load (B s.b (step z h u))) (load (arcSpeed s z h)) 0 := by
  have hp := zero_lt_one.trans (s.hd.trans s.hb)
  have h₁ : HasDerivAt (fun u => (B s.b (step z h u)).1) (arcSpeed s z h).1 0 := by
    have hd : HasDerivAt (fun u => (step z h u).1) h.1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (move z h)
    have hu := (arc_derivative hp (step z h 0).1).scomp 0 hd
    rw [base] at hu
    exact hu
  have h₂ : HasDerivAt (fun u => (B s.b (step z h u)).2) (arcSpeed s z h).2 0 := by
    have hd : HasDerivAt (fun u => (step z h u).2) h.2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (move z h)
    have hu := (arc_derivative hp (step z h 0).2).scomp 0 hd
    rw [base] at hu
    exact hu
  exact h₂.prodMk ((liftPhase.hasFDerivAt.comp_hasDerivAt 0
    (h₁.prodMk (hasDerivAt_const 0 (0:Plane)))).prodMk
      (hasDerivAt_const 0 (0:C(I,ℝ))))

theorem input_norm (s : Survey) (z : EndsE) (hh : ‖h‖ ≤ 1) :
    ‖load (arcSpeed s z h)‖ ≤ 1 := by
  have h₁ : ‖(arcSpeed s z h).1‖ ≤ 1 := by
    simpa [arcSpeed,norm_smul,tangent_unit] using (le_max_left ‖h.1‖ ‖h.2‖).trans hh
  have h₂ : ‖(arcSpeed s z h).2‖ ≤ 1 := by
    simpa [arcSpeed,norm_smul,tangent_unit] using (le_max_right ‖h.1‖ ‖h.2‖).trans hh
  have hl : ‖liftPhase ((arcSpeed s z h).1,0)‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro t
    change ‖((arcSpeed s z h).1,(0:Plane))‖ ≤ 1
    simp [Prod.norm_def,h₁]
  simp only [load,Prod.norm_def,norm_zero,_root_.max_le_iff]
  exact ⟨h₂,hl,zero_le_one⟩

namespace Chord
variable (l : Chord «σ» a b)

def orbit (s : Survey) (q : Study) : Body :=
  state «σ».floor s (l.coeff q.1) (l.valid q.1).simple (B s.b q.2)

def node (s : Survey) (q : Study) : Node := (l.coeff q.1,l.orbit s q)

theorem orbit_smooth (hr : s.b < R) : ContDiff ℝ 3 (l.orbit s) :=
  by
    have h0 : ContDiff ℝ 3 (fun z : Study => l.coeff z.1) := l.smooth.comp contDiff_fst
    have hv := l.launches hr
    have hw := l.trajectories hr
    have hm := (density_smooth «σ».floor s).comp (h0.prodMk (hv.prodMk hw))
    exact hv.prodMk (hw.prodMk hm)

theorem equation (hr : s.b < R) (q : Study) :
    block «σ».floor s (l.node s q) = load (B s.b q.2) :=
  state_eq «σ».floor s (l.valid q.1).agree (l.valid q.1).simple
    (B_open (s.hd.trans s.hb) hr _)

theorem temporal (hr : s.b < R) (ht : t ∈ Icc (0:ℝ) 1) (z : EndsE) :
    T «σ».floor s (l.node s (t,z)) (fixed (l.stop-l.start) (l.orbit s (t,z))) +
      L «σ».floor s (l.node s (t,z)) (changeAt (l.orbit s) (t,z)) = 0 := by
  have hn : HasDerivAt (fun u => l.node s (u,z))
      (l.stop-l.start,changeAt (l.orbit s) (t,z)) t :=
    (l.direction ht).prodMk (change_deriv (l.orbit_smooth hr) t z)
  have hd := ((block_smooth «σ».floor s).differentiable (by norm_num)
    (l.node s (t,z))).hasFDerivAt.comp_hasDerivAt (f := fun u => l.node s (u,z)) t hn
  have he : HasDerivAt (fun u => block «σ».floor s (l.node s (u,z))) 0 t := by
    simp_rw [l.equation hr]
    exact hasDerivAt_const _ _
  exact (block_deriv «σ».floor s (l.node s (t,z)) (l.stop-l.start)
    (changeAt (l.orbit s) (t,z))).symm.trans (hd.unique he)

theorem node_spatial (hr : s.b < R) (t : ℝ) (z h : EndsE) :
    HasDerivAt (fun u => l.node s (t,step z h u))
      (0,shiftAt (l.orbit s) h (t,z)) 0 :=
  (hasDerivAt_const (0:ℝ) (l.coeff t)).prodMk (shift_deriv (l.orbit_smooth hr) t z h)

theorem spatial (hr : s.b < R) (t : ℝ) (z h : EndsE) :
    L «σ».floor s (l.node s (t,z)) (shiftAt (l.orbit s) h (t,z)) = load (arcSpeed s z h) := by
  have hd := ((block_smooth «σ».floor s).differentiable (by norm_num)
    (l.node s (t,z))).hasFDerivAt.comp_hasDerivAt_of_eq 0 (l.node_spatial hr t z h) (by simp)
  have he : HasDerivAt (fun u => block «σ».floor s (l.node s (t,step z h u)))
      (load (arcSpeed s z h)) 0 := by
    simp_rw [l.equation hr]
    exact input_deriv s z h
  exact hd.unique he

theorem mixed (hr : s.b < R) (ht : t ∈ Icc (0:ℝ) 1) (z h : EndsE) :
    let q := l.node s (t,z)
    let d := l.stop-l.start
    let y := shiftAt (l.orbit s) h (t,z)
    let v := changeAt (l.orbit s) (t,z)
    let α := crossAt (l.orbit s) h (t,z)
    (fderiv ℝ (T «σ».floor s) q (0,y) (fixed d q.2) +
      T «σ».floor s q (fderiv ℝ (fixed d) q.2 y)) +
    (fderiv ℝ (L «σ».floor s) q (0,y) v + L «σ».floor s q α) = 0 := by
  let q := l.node s (t,z)
  let d := l.stop-l.start
  let r := l.orbit s
  have ha := l.node_spatial hr t z h
  have hb := shift_deriv (l.orbit_smooth hr) t z h
  have hc := spatial_cross (l.orbit_smooth hr) t z h
  have hL := ((((L_smooth «σ».floor s).differentiable (by norm_num) q).hasFDerivAt
    ).comp_hasDerivAt_of_eq 0 ha (by simp [q])).clm_apply hc
  have hT := ((((T_smooth «σ».floor s).differentiable (by norm_num) q).hasFDerivAt
    ).comp_hasDerivAt_of_eq 0 ha (by simp [q])).clm_apply
      (((fixed_smooth d).differentiable (by norm_num) q.2).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hb (by simp [q,node]))
  have hz : HasDerivAt (fun u =>
      T «σ».floor s (l.node s (t,step z h u)) (fixed d (r (t,step z h u))) +
      L «σ».floor s (l.node s (t,step z h u)) (changeAt r (t,step z h u))) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (0:Body)).congr_of_eventuallyEq
    exact Eventually.of_forall fun u => l.temporal hr ht _
  have he := (hT.add hL).unique hz
  simpa only [Function.comp_apply,base,q,r,d] using! he
end Chord

#print axioms Chord.mixed
end Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
end
