import Helmholtz.P1S5ProjectSpatial
import Helmholtz.P1S5Circle

/-!
Class C. Lemma 5.9, source/main.tex 3082–3112.
Represent a spatially differentiable family by its germ of continuous
circle functions. The ambient Banach algebra allows multiplication
before projection, with no derivative loss.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000

abbrev Field := Plane → ℝ → ℂ

def Spatial (z : Plane) (f : Field) :=
  ∃ F : Plane → Wave, DifferentiableAt ℝ F z ∧ ∀ᶠ u in 𝓝 z, asReal (F u) = f u

def Dx (z v : Plane) (f : Field) (t : ℝ) := fderiv ℝ (fun y => f y t) z v

variable {z : Plane} {f g : Field}

theorem Spatial.fixed (z : Plane) (c : ℂ) : Spatial z (fun _ _ => c) :=
  ⟨fun _ => ContinuousMap.const P1S5Angular.Angle c,differentiableAt_const _,
    Eventually.of_forall fun _ => rfl⟩

theorem Spatial.congr (hf : Spatial z f) (he : f =ᶠ[𝓝 z] g) : Spatial z g := by
  obtain ⟨F,hF,h⟩ := hf
  refine ⟨F,hF,?_⟩
  filter_upwards [h,he] with u hu hv
  exact hu.trans hv

theorem Spatial.atPoint (hf : Spatial z f) (t : ℝ) :
    DifferentiableAt ℝ (fun u => f u t) z := by
  obtain ⟨F,hF,h⟩ := hf
  let L : Wave →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ (t:P1S5Angular.Angle)
  apply (L.differentiableAt.comp z hF).congr_of_eventuallyEq
  filter_upwards [h] with u hu
  exact (congrFun hu t).symm

theorem Spatial.add (hf : Spatial z f) (hg : Spatial z g) :
    Spatial z (fun u t => f u t + g u t) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  refine ⟨fun u => F u + G u,hF.add hG,?_⟩
  filter_upwards [h,k] with u hu hv
  rw [← hu,← hv]
  rfl

theorem Spatial.sub (hf : Spatial z f) (hg : Spatial z g) :
    Spatial z (fun u t => f u t - g u t) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  refine ⟨fun u => F u - G u,hF.sub hG,?_⟩
  filter_upwards [h,k] with u hu hv
  rw [← hu,← hv]
  rfl

theorem Spatial.mul (hf : Spatial z f) (hg : Spatial z g) :
    Spatial z (fun u t => f u t * g u t) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  refine ⟨fun u => F u * G u,hF.mul hG,?_⟩
  filter_upwards [h,k] with u hu hv
  rw [← hu,← hv]
  rfl

theorem Spatial.bar (hf : Spatial z f) : Spatial z (fun u t => conj (f u t)) := by
  obtain ⟨F,hF,h⟩ := hf
  refine ⟨fun u => star (F u),hF.hasFDerivAt.star.differentiableAt,?_⟩
  filter_upwards [h] with u hu
  rw [← hu]
  rfl

theorem Spatial.scale (hf : Spatial z f) (c : ℂ) : Spatial z (fun u t => c*f u t) :=
  (Spatial.fixed z c).mul hf

theorem Spatial.neg (hf : Spatial z f) : Spatial z (fun u t => -f u t) := by
  simpa using hf.scale (-1)

theorem Spatial.sum {ι : Type*} {s : Finset ι} {F : ι → Field}
    (h : ∀ i ∈ s, Spatial z (F i)) :
    Spatial z (fun u t => ∑ i ∈ s, F i u t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Spatial.fixed z 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

#print axioms Spatial.fixed
#print axioms Spatial.congr
#print axioms Spatial.atPoint
#print axioms Spatial.add
#print axioms Spatial.sub
#print axioms Spatial.mul
#print axioms Spatial.bar
#print axioms Spatial.scale
#print axioms Spatial.neg
#print axioms Spatial.sum
end Helmholtz.P1S5Flow
end
