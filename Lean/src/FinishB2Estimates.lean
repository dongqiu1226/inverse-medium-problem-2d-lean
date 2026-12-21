import FinishB2Variations

/-! A common drift bound for all physical segments. The first
variation costs a single spatial derivative of the contrast. Its
endpoint derivatives cost two. No derivative of the C⁴ code is
estimated by a lower-order norm. -/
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
set_option maxHeartbeats 480000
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

variable {s : Survey} {R C U V D t : ℝ} {a b : Medium} {«σ» : Stock R}
    {f : Floor} {q : Node} {z h : EndsE}

def price (C : ℝ) := C + C*C + C * (C*C + C*C + C*C*(C*C))

theorem price_main (hc : 0 ≤ C) : C ≤ price C := by
  unfold price
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ C*C)).trans
    (le_add_of_nonneg_right (by positivity))

theorem price_square (hc : 0 ≤ C) : C*C ≤ price C := by
  unfold price
  exact (le_add_of_nonneg_left hc).trans (le_add_of_nonneg_right (by positivity))

theorem applied {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →L[ℝ] F} {v : E}
    (ha : ‖A‖ ≤ C) (hv : ‖v‖ ≤ U) : ‖A v‖ ≤ C*U :=
  (A.le_opNorm v).trans (mul_le_mul ha hv (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem mixed_bound {d : Model} {y v α : Body} (b : Budget f s C q)
    (hU : 0 ≤ U) (hUV : U ≤ V)
    (h₁ : ‖fixed d q.2‖ ≤ U) (h₂ : ‖fderiv ℝ (fixed d) q.2‖ ≤ V)
    (hy : ‖y‖ ≤ C) (hv : ‖v‖ ≤ C*C*U)
    (he : (fderiv ℝ (T f s) q (0,y) (fixed d q.2) + T f s q (fderiv ℝ (fixed d) q.2 y)) +
      (fderiv ℝ (L f s) q (0,y) v + L f s q α) = 0) :
    ‖α‖ ≤ price C * V := by
  have hc := zero_le_one.trans b.one
  have hV := hU.trans hUV
  have hz : ‖((0:Model),y)‖ ≤ C := by
    rw [Prod.norm_def,norm_zero]
    exact max_le hc hy
  have hA := applied (applied b.T' hz) (h₁.trans hUV)
  have hB := applied b.cost (applied h₂ hy)
  have hD := applied (applied b.L' hz)
    (hv.trans (mul_le_mul_of_nonneg_left hUV (mul_nonneg hc hc)))
  have hE := (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hD)
  rw [← add_assoc] at he
  have hP : C*(C*C+C*C+C*C*(C*C)) ≤ price C := by
    unfold price
    exact le_add_of_nonneg_left (by positivity)
  apply (b.inverse α).trans
  rw [eq_neg_of_add_eq_zero_right he,norm_neg]
  exact (mul_le_mul_of_nonneg_left hE hc).trans
    ((show C * (C*C*V+C*(V*C)+C*C*(C*C*V)) =
        C*(C*C+C*C+C*C*(C*C)) * V by ring).trans_le
      (mul_le_mul_of_nonneg_right hP hV))

structure Drift (r : Trace) (C U V : ℝ) : Prop where
  one : 1 ≤ C
  size : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, ‖r (t,z)‖ ≤ C
  shift : ∀ t ∈ Icc (0:ℝ) 1, ∀ z h, ‖h‖ ≤ 1 → ‖shiftAt r h (t,z)‖ ≤ C
  change : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, ‖changeAt r (t,z)‖ ≤ C*U
  mixed : ∀ t ∈ Icc (0:ℝ) 1, ∀ z h, ‖h‖ ≤ 1 → ‖crossAt r h (t,z)‖ ≤ C*V

namespace Chord
variable (l : Chord «σ» a b)

theorem move_bound (hr : s.b < R) (p : Scales.Prior (perturbE a b) D)
    (ht : t ∈ Icc (0:ℝ) 1) (z : EndsE) (hb : Budget «σ».floor s C (l.node s (t,z))) :
    ‖changeAt (l.orbit s) (t,z)‖ ≤ C*C*firstJet (perturbE a b) := by
  apply (hb.inverse _).trans
  rw [eq_neg_of_add_eq_zero_right (l.temporal hr ht z),norm_neg,mul_assoc]
  exact mul_le_mul_of_nonneg_left (applied hb.cost (charges l p (l.orbit s (t,z))).1)
    (zero_le_one.trans hb.one)

theorem shift_bound (hr : s.b < R) (t : ℝ) (z : EndsE) (hh : ‖h‖ ≤ 1)
    (hb : Budget «σ».floor s C (l.node s (t,z))) :
    ‖shiftAt (l.orbit s) h (t,z)‖ ≤ C := by
  apply (hb.inverse _).trans
  rw [l.spatial hr]
  exact mul_le_of_le_one_right (zero_le_one.trans hb.one) (input_norm s z hh)

theorem drift (hr : s.b < R) (p : Scales.Prior (perturbE a b) D) (hC : 1 ≤ C)
    (hb : ∀ k : «σ».K, ∀ z : EndsE, Budget «σ».floor s C («σ».point s (k,B s.b z))) :
    Drift (l.orbit s) (price C) (firstJet (perturbE a b)) (secondJet (perturbE a b)) := by
  have hc := zero_le_one.trans hC
  have h (t : ℝ) (z : EndsE) : Budget «σ».floor s C (l.node s (t,z)) := hb (l.inner t) z
  refine ⟨hC.trans (price_main hc),fun t _ z => (h t z).size.trans (price_main hc),
    fun t _ z _ hh => (l.shift_bound hr t z hh (h t z)).trans (price_main hc),
    fun t ht z => (l.move_bound hr p ht z (h t z)).trans
      (mul_le_mul_of_nonneg_right (price_square hc) (charge_pos p).1),?_⟩
  intro t ht z g hg
  exact mixed_bound (d:=l.stop-l.start) (y:=shiftAt (l.orbit s) g (t,z))
    (v:=changeAt (l.orbit s) (t,z)) (α:=crossAt (l.orbit s) g (t,z))
    (h t z) (charge_pos p).1 (charge_pos p).2
    (charges l p (l.orbit s (t,z))).1 (charges l p (l.orbit s (t,z))).2 (l.shift_bound hr t z hg (h t z))
    (l.move_bound hr p ht z (h t z)) (l.mixed hr ht z g)
end Chord

#print axioms Chord.drift
end Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
end
