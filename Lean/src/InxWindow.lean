import InxSpectrum

/-!
TeX 2404–2414. Differentiate the finite spherical spectral window.
The generator need not be a bounded operator on the full Hilbert
space. Only the vectors w and d=Dw enter, and only their cutoffs are
expanded into a finite sum of eigenspaces.
-/
noncomputable section
open Finset
open scoped Real

namespace Helmholtz.Instability.Sphere
open Helmholtz.Optimality.AngularParity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D : ℕ → Submodule ℂ E} {U : ℝ → E →L[ℂ] E}
  {A C : E →L[ℂ] E} {w d : E}

def Windowed (D : ℕ → Submodule ℂ E) (C : E →L[ℂ] E) (w d : E) : Prop :=
  ∃ S : Finset ℕ, ∃ v : ℕ → E, (∀ j ∈ S, v j ∈ D j) ∧
    C w = ∑ j ∈ S, v j ∧
    C d = ∑ j ∈ S, (((j:ℝ)+1/2:ℝ):ℂ) • v j

theorem phase_derivative (ν t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ turn (-(s*ν)))
      (-Complex.I*(ν:ℂ)*turn (-(t*ν))) t := by
  have h := ((((hasDerivAt_id' t).mul_const ν).neg).ofReal_comp.mul_const Complex.I).cexp
  convert h using 1
  <;> simp [turn,Function.comp_def]
  <;> ring

theorem degree_derivative (hd : Degrees D U A) {j : ℕ} {x : E} (hx : x ∈ D j)
    (t : ℝ) : HasDerivAt (fun s ↦ U s x)
      ((-Complex.I) • U t ((((j:ℝ)+1/2:ℝ):ℂ) • x)) t := by
  have he : (fun s ↦ U s x) = fun s ↦ turn (-(s*((j:ℝ)+1/2))) • x :=
    funext (hd.2 _ _ hx).2
  rw [he,map_smul,(hd.2 _ _ hx).2,smul_smul,smul_smul]
  exact (phase_derivative ((j:ℝ)+1/2) t).smul_const x

theorem finite_derivative (hd : Degrees D U A) (S : Finset ℕ) (v : ℕ → E)
    (hv : ∀ j ∈ S, v j ∈ D j) (t : ℝ) :
    HasDerivAt (fun s ↦ U s (∑ j ∈ S, v j))
      ((-Complex.I) • U t (∑ j ∈ S, (((j:ℝ)+1/2:ℝ):ℂ) • v j)) t := by
  induction S using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const t (0:E))
  | @insert j S hj ih =>
    have h₁ := degree_derivative hd (hv j (mem_insert_self _ _)) t
    have h₂ := ih (fun i hi ↦ hv i (mem_insert.mpr (Or.inr hi)))
    simp only [sum_insert hj,map_add,smul_add]
    exact h₁.add h₂

theorem reverse_derivative (hd : Degrees D U A) (hw : Windowed D C w d) (t : ℝ) :
    HasDerivAt (fun s ↦ U (π-s) (C w)) (Complex.I • U (π-t) (C d)) t := by
  obtain ⟨S,v,hv,hw,he⟩ := hw
  rw [hw,he]
  have h := (finite_derivative hd S v hv (π-t)).scomp t ((hasDerivAt_id' t).const_sub π)
  simpa [Function.comp_def] using h

def defect (ν : ℝ) (w d : E) := d - (ν:ℂ) • w

def path (U : ℝ → E →L[ℂ] E) (C : E →L[ℂ] E) (ν : ℝ) (w : E) (t : ℝ) :=
  turn (-(t*ν)) • U (π-t) (C w)

theorem path_derivative (hd : Degrees D U A) (hw : Windowed D C w d) (ν t : ℝ) :
    HasDerivAt (path U C ν w)
      ((Complex.I * turn (-(t*ν))) • U (π-t) (C (defect ν w d))) t := by
  have he := (phase_derivative ν t).smul (reverse_derivative hd hw t)
  convert he using 1
  <;> first | rfl | (simp only [defect,map_sub,map_smul,smul_sub,smul_smul]; module)

#print axioms phase_derivative
#print axioms degree_derivative
#print axioms finite_derivative
#print axioms reverse_derivative
#print axioms path_derivative

end Helmholtz.Instability.Sphere
end
