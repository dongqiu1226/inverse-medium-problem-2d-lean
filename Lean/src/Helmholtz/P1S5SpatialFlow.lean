import Helmholtz.P1S5Separate

/-!
Class C. Lemma 5.9, source/main.tex 3021–3028, 3102–3112.
Spatial differentiation commutes with flow time integration. This
uses only finite sums, linearity and the fundamental theorem.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000

variable {z v : Plane} {f g : Field} {F G : TimeField}

theorem Dx_add (hf : Spatial z f) (hg : Spatial z g) (v : Plane) (t : ℝ) :
    Dx z v (fun u θ => f u θ + g u θ) t = Dx z v f t + Dx z v g t := by
  change fderiv ℝ ((fun u => f u t) + (fun u => g u t)) z v = _
  rw [((hf.atPoint t).hasFDerivAt.add (hg.atPoint t).hasFDerivAt).fderiv]
  rfl

theorem Dx_sub (hf : Spatial z f) (hg : Spatial z g) (v : Plane) (t : ℝ) :
    Dx z v (fun u θ => f u θ - g u θ) t = Dx z v f t - Dx z v g t := by
  change fderiv ℝ ((fun u => f u t) - (fun u => g u t)) z v = _
  rw [((hf.atPoint t).hasFDerivAt.sub (hg.atPoint t).hasFDerivAt).fderiv]
  rfl

theorem Dx_scale (hf : Spatial z f) (v : Plane) (t : ℝ) (c : ℂ) :
    Dx z v (fun u θ => c * f u θ) t = c * Dx z v f t := by
  unfold Dx
  rw [((hf.atPoint t).hasFDerivAt.const_mul c).fderiv]
  rfl

theorem Dx_mul (hf : Spatial z f) (hg : Spatial z g) (v : Plane) (t : ℝ) :
    Dx z v (fun u θ => f u θ * g u θ) t =
      Dx z v f t * g z t + f z t * Dx z v g t := by
  change fderiv ℝ ((fun u => f u t) * (fun u => g u t)) z v = _
  rw [((hf.atPoint t).hasFDerivAt.mul (hg.atPoint t).hasFDerivAt).fderiv]
  change f z t * Dx z v g t + g z t * Dx z v f t = _
  ring

theorem Dx_sum {ι : Type*} {s : Finset ι} {f : ι → Field}
    (h : ∀ i ∈ s, Spatial z (f i)) (v : Plane) (t : ℝ) :
    Dx z v (fun u θ => ∑ i ∈ s, f i u θ) t = ∑ i ∈ s, Dx z v (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Dx]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Spatial z (f j) := fun j hj => h j (mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [Dx_add (h i (mem_insert_self _ _)) (Spatial.sum hs),ih hs]

theorem Separate.derivative (hf : Separate z F) (v : Plane) (s t : ℝ) :
    HasDerivAt (fun r => Dx z v (P1S5Flow.primitive F r) t) (Dx z v (F s) t) s := by
  induction hf with
  | @term a f ha h =>
    have he : P1S5Flow.primitive (fun r u θ => a r * f u θ) =
        fun r u θ => (∫ x in (0:ℝ)..r, a x) * f u θ := by
      funext r u θ
      simp only [P1S5Flow.primitive,intervalIntegral.integral_mul_const]
    rw [he]
    simp_rw [Dx_scale h]
    exact (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 s)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).mul_const _
  | @add F G h k ih jh =>
    rw [h.integral_add k,Dx_add (h.slice s) (k.slice s)]
    simp_rw [fun r => Dx_add (h.primitive.slice r) (k.primitive.slice r)]
    exact ih.add jh

#print axioms Dx_add
#print axioms Dx_sub
#print axioms Dx_scale
#print axioms Dx_mul
#print axioms Dx_sum
#print axioms Separate.derivative
end Helmholtz.P1S5Flow
end
