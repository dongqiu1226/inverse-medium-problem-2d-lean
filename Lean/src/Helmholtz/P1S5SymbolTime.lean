import Helmholtz.P1S5SymbolAlgebra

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

abbrev TimedField := ℝ → ScaledField

inductive Timed (A : Set Plane) (N : ℕ) (p : ℝ) : TimedField → Prop
  | term {a : ℝ → ℂ} {f : ScaledField} : Continuous a → Symbol A N p f →
      Timed A N p (fun s h u t => a s * f h u t)
  | add {f g : TimedField} : Timed A N p f → Timed A N p g →
      Timed A N p (fun s h u t => f s h u t + g s h u t)

variable {A : Set Plane} {N : ℕ} {p q : ℝ} {f g : TimedField}

theorem Timed.static {u : ScaledField} (hu : Symbol A N p u) : Timed A N p (fun _ => u) := by
  simpa using (Timed.term (a:=fun _ => (1:ℂ)) continuous_const hu)

theorem Timed.zero (A : Set Plane) (N : ℕ) (p : ℝ) : Timed A N p (fun _ _ _ _ => 0) :=
  Timed.static (Symbol.zero A N p)

theorem Timed.time (hf : Timed A N p f) (h : ℝ) (u : Plane) (t : ℝ) :
    Continuous (fun s => f s h u t) := by
  induction hf with
  | term hc _ => exact hc.mul continuous_const
  | add _ _ ih jh => exact ih.add jh

theorem Timed.slice (hf : Timed A N p f) (s : ℝ) : Symbol A N p (f s) := by
  induction hf with
  | term _ h => exact h.scale _
  | add _ _ ih jh => exact ih.add jh

theorem Timed.mul (hf : Timed A N p f) (hg : Timed A N q g) :
    Timed A N (p+q) (fun s h u t => f s h u t * g s h u t) := by
  induction hf with
  | @term a f ha hf =>
    induction hg with
    | @term b g hb hg =>
      convert Timed.term (ha.mul hb) (hf.mul hg) using 1
      funext s h u t
      simp only [Pi.mul_apply]
      ring
    | add _ _ ih jh =>
      convert ih.add jh using 1
      funext s h u t
      ring
  | add _ _ ih jh =>
    convert ih.add jh using 1
    funext s h u t
    ring

theorem Timed.sum {ι : Type*} {I : Finset ι} {F : ι → TimedField}
    (h : ∀ i ∈ I, Timed A N p (F i)) :
    Timed A N p (fun s h u t => ∑ i ∈ I, F i s h u t) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Timed.zero A N p
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

def accumulate (f : TimedField) : TimedField :=
  fun s h u t => ∫ r in (0:ℝ)..s, f r h u t

theorem Timed.integral_add (hf : Timed A N p f) (hg : Timed A N p g) :
    accumulate (fun s h u t => f s h u t + g s h u t) =
      fun s h u t => accumulate f s h u t + accumulate g s h u t := by
  funext s h u t
  exact intervalIntegral.integral_add ((hf.time h u t).intervalIntegrable 0 s)
    ((hg.time h u t).intervalIntegrable 0 s)

theorem Timed.accumulate (hf : Timed A N p f) : Timed A N p (P1S5Flow.accumulate f) := by
  induction hf with
  | @term a f ha h =>
    have hc : Continuous (fun s => ∫ r in (0:ℝ)..s, a r) :=
      continuous_iff_continuousAt.mpr fun s =>
        (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 s)
          ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).continuousAt
    convert Timed.term hc h using 1
    funext s h u t
    simp only [P1S5Flow.accumulate,intervalIntegral.integral_mul_const]
  | add h k ih jh =>
    rw [h.integral_add k]
    exact ih.add jh

theorem Timed.relax (hf : Timed A N p f) (hp : q ≤ p) : Timed A N q f := by
  induction hf with
  | term hc h => exact Timed.term hc (h.relax hp)
  | add _ _ ih jh => exact ih.add jh

theorem Timed.scale (hf : Timed A N p f) (c : ℂ) :
    Timed A N p (fun s h y t => c*f s h y t) := by
  simpa only [zero_add] using (Timed.static (Symbol.fixed A N c)).mul hf

#print axioms Timed.relax
#print axioms Timed.scale
#print axioms Timed.static
#print axioms Timed.zero
#print axioms Timed.time
#print axioms Timed.slice
#print axioms Timed.mul
#print axioms Timed.sum
#print axioms Timed.integral_add
#print axioms Timed.accumulate
end Helmholtz.P1S5Flow
end
