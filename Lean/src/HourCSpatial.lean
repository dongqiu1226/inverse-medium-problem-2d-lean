import HourCChart
import HourCRapid

/-!
Derivative of the left symbol when hD_y hits the amplitude. The
coefficient −i has unit norm and a single new spatial derivative
is used, without any dependence on frequency or mode.
-/
noncomputable section
open scoped ContDiff
namespace Helmholtz.Instability.RealWindow.Symbol

variable {J : ℕ} {Y : Type} {c R : ℝ}

def shiftRow (a : Axis) (u : rows c R) : rows c R :=
  ⟨fun α x η => u.val (α ++ [a]) x η,by
    refine ⟨?_,?_,?_⟩
    · intro α x η hη
      exact u.property.1 _ _ _ hη
    · intro α x η hη
      exact u.property.2.1 _ _ _ hη
    intro b α x η hη
    exact u.property.2.2 b (α ++ [a]) x η hη⟩

def spatial (c R : ℝ) (a : Axis) : rows c R →+ rows c R where
  toFun u := product (fun _ => -Complex.I) (fun _ _ => contDiffAt_const) (shiftRow a u)
  map_zero' := by
    apply Subtype.ext
    funext α x η
    change -Complex.I * (0:ℂ) = 0
    rw [mul_zero]
  map_add' u v := by
    apply Subtype.ext
    funext α x η
    change -Complex.I * (u.val (α ++ [a]) x η + v.val (α ++ [a]) x η) = _
    rw [mul_add]
    rfl

def adjacent (a : Axis) (z : Site c R) : Site c R :=
  ⟨z.α ++ [a],z.x,z.η,z.inside⟩

theorem spatial_value (a : Axis) (u : rows c R) (z : Site c R) (j : ℕ) :
    (jets c R).value z j (spatial c R a u) =
    -Complex.I * (jets c R).value (adjacent a z) j u :=
  constant_jet (-Complex.I) j (smooth u (adjacent a z) j)

def spatialStep (c R : ℝ) (a : Axis) : Step J Y (rows c R) := fun _ => spatial c R a

theorem spatial_stable (c R : ℝ) (a : Axis) :
    StableStep (jets c R) (spatialStep (J := J) (Y := Y) c R a) := by
  intro l s f hf t
  obtain ⟨C,hC,h⟩ := hf (t+1)
  refine ⟨C,hC,h.mono ?_⟩
  intro w hw z hz j hj
  have ht : (jets c R).tier (adjacent a z) ≤ t+1 := by
    change z.α.length ≤ t at hz
    change (z.α ++ [a]).length ≤ t+1
    simp only [List.length_append,List.length_singleton]
    omega
  unfold spatialStep
  rw [spatial_value,norm_mul,norm_neg,Complex.norm_I,one_mul]
  exact hw _ ht _ (by omega)

theorem spatial_derivative (a : Axis) (u : rows c R) (x : Base) (η : ℝ)
    (hη : η ∈ zone c R) :
    (spatial c R a u).val [] x η =
    -Complex.I * deriv (fun t => u.val [] (line x a t) η) 0 := by
  rw [(u.property.2.2 a [] x η hη).deriv]
  rfl

#print axioms spatial_stable
#print axioms spatial_derivative
end Helmholtz.Instability.RealWindow.Symbol
end
