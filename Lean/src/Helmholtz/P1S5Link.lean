import Mathlib

/-!
Class C. Lemma 5.9, source/main.tex 3021–3028, 3092–3100.
Separate real flow time from angular variables. A finite sum of products
of a continuous time function and an angular derivative pair stays in
that class upon time integration. Thus the proof of angular compatibility
does not use a general parameter differentiation theorem.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Finset
set_option maxHeartbeats 1450000

abbrev Path := ℝ → ℝ → ℂ

inductive Link : Path → Path → Prop
  | term {a f g : ℝ → ℂ} : Continuous a → (∀ θ, HasDerivAt f (g θ) θ) →
      Link (fun s θ => a s*f θ) (fun s θ => a s*g θ)
  | add {f g u v : Path} : Link f g → Link u v →
      Link (fun s θ => f s θ + u s θ) (fun s θ => g s θ + v s θ)

variable {f g u v : Path}

theorem Link.static {a b : ℝ → ℂ} (h : ∀ θ, HasDerivAt a (b θ) θ) :
    Link (fun _ => a) (fun _ => b) := by
  simpa using (Link.term (a:=fun _ => (1:ℂ)) continuous_const h)

theorem Link.constant (z : ℂ) :
    Link (fun _ _ => z) (fun _ _ => 0) := Link.static (fun θ => hasDerivAt_const _ _)

theorem Link.eval (h : Link f g) (s θ : ℝ) : HasDerivAt (f s) (g s θ) θ := by
  induction h with
  | term _ hd => exact (hd θ).const_mul _
  | add _ _ ih jh => exact ih.add jh

theorem Link.time (h : Link f g) (θ : ℝ) :
    Continuous (fun s => f s θ) ∧ Continuous (fun s => g s θ) := by
  induction h with
  | term hc _ => exact ⟨hc.mul continuous_const,hc.mul continuous_const⟩
  | add _ _ ih jh => exact ⟨ih.1.add jh.1,ih.2.add jh.2⟩

theorem Link.mul (h : Link f g) (k : Link u v) :
    Link (fun s θ => f s θ*u s θ) (fun s θ => g s θ*u s θ + f s θ*v s θ) := by
  induction h with
  | @term a f g ha hd =>
    induction k with
    | @term b u v hb he =>
      have h := Link.term (ha.mul hb) (fun θ => (hd θ).mul (he θ))
      convert h using 1 <;> funext s θ <;> simp only [Pi.mul_apply] <;> ring
    | add _ _ ih jh =>
      convert ih.add jh using 1 <;> funext s θ <;> ring
  | add _ _ ih jh =>
    convert ih.add jh using 1 <;> funext s θ <;> ring

theorem Link.scale (h : Link f g) (z : ℂ) :
    Link (fun s θ => z*f s θ) (fun s θ => z*g s θ) := by
  simpa using (Link.constant z).mul h

theorem Link.sum {ι : Type*} {S : Finset ι} {F G : ι → Path}
    (h : ∀ i ∈ S, Link (F i) (G i)) :
    Link (fun s θ => ∑ i ∈ S, F i s θ) (fun s θ => ∑ i ∈ S, G i s θ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Link.constant 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

def integrate (f : Path) : Path := fun t θ => ∫ s in (0:ℝ)..t, f s θ

theorem integrate_add (h : Link f g) (k : Link u v) :
    integrate (fun s θ => f s θ + u s θ) =
      fun t θ => integrate f t θ + integrate u t θ := by
  funext t θ
  exact intervalIntegral.integral_add ((h.time θ).1.intervalIntegrable 0 t)
    ((k.time θ).1.intervalIntegrable 0 t)

theorem Link.primitive (h : Link f g) : Link (integrate f) (integrate g) := by
  induction h with
  | @term a f g ha hd =>
    have hc : Continuous (fun t => ∫ s in (0:ℝ)..t, a s) :=
      continuous_iff_continuousAt.mpr fun t =>
        (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
          ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).continuousAt
    convert Link.term hc hd using 1 <;> funext t θ <;>
      simp only [integrate,intervalIntegral.integral_mul_const]
  | @add f g u v h k ih jh =>
    have he : integrate (fun s θ => g s θ + v s θ) =
        fun t θ => integrate g t θ + integrate v t θ := by
      funext t θ
      exact intervalIntegral.integral_add ((h.time θ).2.intervalIntegrable 0 t)
        ((k.time θ).2.intervalIntegrable 0 t)
    rw [integrate_add h k,he]
    exact ih.add jh

#print axioms Link.static
#print axioms Link.constant
#print axioms Link.eval
#print axioms Link.time
#print axioms Link.mul
#print axioms Link.scale
#print axioms Link.sum
#print axioms integrate_add
#print axioms Link.primitive
end Helmholtz.P1S5Flow
end
