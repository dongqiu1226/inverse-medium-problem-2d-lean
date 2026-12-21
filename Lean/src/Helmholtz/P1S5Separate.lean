import Helmholtz.P1S5Spatial

/-!
Class C. Lemma 5.9, source/main.tex 3021–3028, 3092–3103.
Algebra of separated flow times. Only the finite Picard iterates
are required at each fixed jet order.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000

abbrev TimeField := ℝ → Field

inductive Separate (z : Plane) : TimeField → Prop
  | term {a : ℝ → ℂ} {f : Field} : Continuous a → Spatial z f →
      Separate z (fun s u t => a s * f u t)
  | add {f g : TimeField} : Separate z f → Separate z g →
      Separate z (fun s u t => f s u t + g s u t)

variable {z : Plane} {f g : TimeField}

theorem Separate.static {u : Field} (hu : Spatial z u) : Separate z (fun _ => u) := by
  simpa using (Separate.term (a:=fun _ => (1:ℂ)) continuous_const hu)

theorem Separate.fixed (z : Plane) (c : ℂ) : Separate z (fun _ _ _ => c) :=
  Separate.static (Spatial.fixed z c)

theorem Separate.time (hf : Separate z f) (u : Plane) (t : ℝ) :
    Continuous (fun s => f s u t) := by
  induction hf with
  | term hc _ => exact hc.mul continuous_const
  | add _ _ ih jh => exact ih.add jh

theorem Separate.slice (hf : Separate z f) (s : ℝ) : Spatial z (f s) := by
  induction hf with
  | term _ h => exact h.scale _
  | add _ _ ih jh => exact ih.add jh

theorem Separate.mul (hf : Separate z f) (hg : Separate z g) :
    Separate z (fun s u t => f s u t * g s u t) := by
  induction hf with
  | @term a f ha hf =>
    induction hg with
    | @term b g hb hg =>
      convert Separate.term (ha.mul hb) (hf.mul hg) using 1
      funext s u t
      simp only [Pi.mul_apply]
      ring
    | add _ _ ih jh =>
      convert ih.add jh using 1
      funext s u t
      ring
  | add _ _ ih jh =>
    convert ih.add jh using 1
    funext s u t
    ring

theorem Separate.sum {ι : Type*} {I : Finset ι} {F : ι → TimeField}
    (h : ∀ i ∈ I, Separate z (F i)) :
    Separate z (fun s u t => ∑ i ∈ I, F i s u t) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Separate.fixed z 0
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

def primitive (f : TimeField) : TimeField :=
  fun s u t => ∫ r in (0:ℝ)..s, f r u t

theorem Separate.integral_add (hf : Separate z f) (hg : Separate z g) :
    primitive (fun s u t => f s u t + g s u t) =
      fun s u t => primitive f s u t + primitive g s u t := by
  funext s u t
  exact intervalIntegral.integral_add ((hf.time u t).intervalIntegrable 0 s)
    ((hg.time u t).intervalIntegrable 0 s)

theorem Separate.primitive (hf : Separate z f) : Separate z (P1S5Flow.primitive f) := by
  induction hf with
  | @term a f ha h =>
    have hc : Continuous (fun s => ∫ r in (0:ℝ)..s, a r) :=
      continuous_iff_continuousAt.mpr fun s =>
        (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 s)
          ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).continuousAt
    convert Separate.term hc h using 1
    funext s u t
    simp only [P1S5Flow.primitive,intervalIntegral.integral_mul_const]
  | add h k ih jh =>
    rw [h.integral_add k]
    exact ih.add jh

#print axioms Separate.static
#print axioms Separate.fixed
#print axioms Separate.time
#print axioms Separate.slice
#print axioms Separate.mul
#print axioms Separate.sum
#print axioms Separate.integral_add
#print axioms Separate.primitive
end Helmholtz.P1S5Flow
end
