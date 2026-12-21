import Helmholtz.P1S5Coordinates

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
A fixed displacement removes the derivatives of the angular variable.
The affine map has derivative of norm at most one and zero Hessian.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Helmholtz.Data
open scoped ContDiff
set_option maxHeartbeats 1200000

def held (z y : Plane) : Polar := (y-z,‖z‖,‖z‖⁻¹ • z)

theorem held_coords (z y : Plane) : held z y = coords (y-z,y) := by
  simp [held,coords,radius]

theorem held_distinct {z : Plane} (hz : z ≠ 0) (y : Plane) :
    (y-z,y).1 ≠ (y-z,y).2 := by
  simpa using hz

theorem held_deriv (z : Plane) :
    fderiv ℝ (held z) = fun _ => ContinuousLinearMap.inl ℝ Plane (ℝ × Plane) := by
  funext y
  have h : HasFDerivAt (held z) (ContinuousLinearMap.inl ℝ Plane (ℝ × Plane)) y :=
    ((hasFDerivAt_id y).sub_const z).prodMk
      (hasFDerivAt_const (𝕜:=ℝ) (‖z‖,‖z‖⁻¹ • z) y)
  exact h.fderiv

theorem held_bound {L : ℝ} {F : Polar → ℝ} {z y : Plane}
    (h : Bounded L F (held z y)) : Bounded (2*L) (F ∘ held z) y := by
  have ha : ContDiff ℝ 2 (held z) := by unfold held; fun_prop
  refine ⟨h.1.comp y ha.contDiffAt,?_⟩
  intro i hi
  have hj (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ i) :
      ‖iteratedFDeriv ℝ j (held z) y‖ ≤ (1:ℝ)^j := by
    have h₂ : j ≤ 2 := hj'.trans hi
    interval_cases j
    · rw [norm_iteratedFDeriv_one,held_deriv,one_pow]
      exact ContinuousLinearMap.norm_inl_le_one ℝ Plane (ℝ × Plane)
    change ‖iteratedFDeriv ℝ (1+1) (held z) y‖ ≤ (1:ℝ)^2
    rw [← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_one,held_deriv,fderiv_const_apply,norm_zero]
    positivity
  refine (local_comp h ha.contDiffAt hi hj).trans ?_
  have he : (i.factorial:ℝ) ≤ 2 := by interval_cases i <;> norm_num [Nat.factorial]
  rw [one_pow,mul_one]
  exact mul_le_mul_of_nonneg_right he h.pos

#print axioms held_coords
#print axioms held_distinct
#print axioms held_deriv
#print axioms held_bound
end Helmholtz.P1S5Polar
end
