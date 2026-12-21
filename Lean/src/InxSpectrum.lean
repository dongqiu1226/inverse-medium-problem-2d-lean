import AngularIncidence

/-!
TeX 2390–2401. The phase of the antipodal half-wave on the sphere,
including the Maslov factor −i. Only the complete degree expansion,
the half-integer eigenvalues and the parity of spherical harmonics
are inputs to the operator identity.
-/
noncomputable section
open Filter
open scoped Real Topology

namespace Helmholtz.Instability.Sphere
open Helmholtz.Optimality.AngularParity

def parameter (lam₀ k : ℝ) := Real.sqrt ((k/lam₀)^2+1/4)
def factor (ν : ℝ) := -Complex.I * turn (π*ν)
def halfPhase (lam₀ k : ℝ) := factor (parameter lam₀ k)

theorem parameter_square (lam₀ k : ℝ) :
    (parameter lam₀ k)^2 = (k/lam₀)^2+1/4 := Real.sq_sqrt (by positivity)

theorem factor_norm (ν : ℝ) : ‖factor ν‖=1 := by
  rw [factor,norm_mul,norm_neg,Complex.norm_I,turn_unit,one_mul]

theorem factor_cancel (ν : ℝ) : turn (-(π*ν)) * factor ν = -Complex.I := by
  rw [factor,mul_left_comm,← turn_add,neg_add_cancel,turn_zero,mul_one]

theorem half_phase_degree (j : ℕ) :
    turn (-(π*((j:ℝ)+1/2))) = -Complex.I * (-1:ℂ)^j := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_add,show -(π*(1/2)) = -(π/2) by ring,turn_formula]
    simp
  | succ j ih =>
    rw [Nat.cast_succ,show -(π*((j:ℝ)+1+1/2)) = -(π*((j:ℝ)+1/2)) + (-π) by ring,
      turn_add,ih,turn_formula]
    simp [pow_succ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The degree subspaces may have arbitrary multiplicity. -/
def Degrees (D : ℕ → Submodule ℂ E) (U : ℝ → E →L[ℂ] E) (A : E →L[ℂ] E) : Prop :=
  (∀ w : E, ∃ v : ℕ → E, HasSum v w ∧ ∀ j, v j ∈ D j) ∧
  ∀ j : ℕ, ∀ x ∈ D j, A x = (-1:ℂ)^j • x ∧
    ∀ t : ℝ, U t x = turn (-(t*((j:ℝ)+1/2))) • x

theorem spectral_half {D : ℕ → Submodule ℂ E} {U : ℝ → E →L[ℂ] E}
    {A : E →L[ℂ] E} (hd : Degrees D U A) (w : E) :
    U π w = (-Complex.I) • A w := by
  obtain ⟨v,hv,hD⟩ := hd.1 w
  have h₁ := (U π).hasSum hv
  have h₂ := ((-Complex.I) • A).hasSum hv
  have he : (fun j ↦ U π (v j)) = fun j ↦ ((-Complex.I) • A) (v j) := by
    funext j
    obtain ⟨ha,hu⟩ := hd.2 j _ (hD j)
    rw [hu,half_phase_degree,smul_apply,ha,mul_smul]
  change HasSum (fun j ↦ U π (v j)) (U π w) at h₁
  rw [he] at h₁
  exact h₁.unique h₂

theorem half_difference {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x y : X) (ν : ℝ) :
    ‖x - factor ν • y‖ = ‖turn (-(π*ν)) • x - (-Complex.I) • y‖ := by
  have h := norm_smul (turn (-(π*ν))) (x-factor ν • y)
  rw [turn_unit,one_mul,smul_sub,smul_smul,factor_cancel] at h
  exact h.symm

#print axioms parameter_square
#print axioms factor_norm
#print axioms factor_cancel
#print axioms half_phase_degree
#print axioms spectral_half
#print axioms half_difference

end Helmholtz.Instability.Sphere
end
