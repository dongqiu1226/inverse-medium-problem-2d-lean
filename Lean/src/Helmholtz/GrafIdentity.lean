import Helmholtz.Graf

/- The scalar interface shared with the standalone lean-DLMF calculation. -/
noncomputable section
namespace Helmholtz.Continuation
open Helmholtz.Bessel

def angularPair (j : ℕ) (θ : ℝ) : ℂ :=
  if j = 0 then 1 else Complex.exp ((j : ℂ) * Complex.I * θ) +
    Complex.exp (-((j : ℂ) * Complex.I * θ))

def PolarGraf (H : ℝ → ℕ → ℂ) (k : ℝ) : Prop :=
  ∀ r s : ℝ, 0 ≤ r → r ≤ 9/8 → 4 ≤ s → ∀ θ : ℝ,
    HasSum (fun j : ℕ => angularPair j θ * (J j (k*r) * H (k*s) j))
      (H (k * ‖(s : ℂ) - r * Complex.exp (-(Complex.I * θ))‖) 0)

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem angularPair_bound (j : ℕ) (θ : ℝ) : ‖angularPair j θ‖ ≤ 2 := by
  by_cases hj : j = 0
  · simp [angularPair, hj]
    <;> norm_num
  rw [angularPair, if_neg hj]
  refine (norm_add_le _ _).trans ?_
  rw [show (j : ℂ) * Complex.I * θ = ((j * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -(((j * θ : ℝ) : ℂ) * Complex.I) = ((-(j * θ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
  norm_num

#print axioms angularPair_bound
end Helmholtz.Continuation
end
