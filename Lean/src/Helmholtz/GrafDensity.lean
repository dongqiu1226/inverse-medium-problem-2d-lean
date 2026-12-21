import Helmholtz.GrafIntegration

/- Actual paired Fourier monomials for the normalized angular measure.
No orthogonality or coefficient identity of a grouped density is assumed. -/
noncomputable section
namespace Helmholtz.Continuation.GrafDensity
open MeasureTheory Helmholtz.Bessel
open scoped Real

def pair {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (d : ℤ → G) (a : ℕ → Bool → ℂ) (j : ℕ) :=
  if j = 0 then a j true • d (j : ℤ)
  else a j true • d (j : ℤ) + a j false • d (-(j : ℤ))

section
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {d : ℤ → G} (hd : Orthonormal ℂ d) (a : ℕ → Bool → ℂ)
include hd

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem pair_orth (i j : ℕ) (h : i ≠ j) :
    inner ℂ (pair d a i) (pair d a j) = 0 := by
  have hpp : inner ℂ (d i) (d j) = 0 := hd.inner_eq_zero (by omega)
  have hpm : inner ℂ (d i) (d (-(j : ℤ))) = 0 := hd.inner_eq_zero (by omega)
  have hmp : inner ℂ (d (-(i : ℤ))) (d j) = 0 := hd.inner_eq_zero (by omega)
  have hmm : inner ℂ (d (-(i : ℤ))) (d (-(j : ℤ))) = 0 := hd.inner_eq_zero (by omega)
  unfold pair
  split_ifs <;>
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hpp, hpm, hmp, hmm, mul_zero, add_zero]

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem pair_norm (j : ℕ) : ‖pair d a j‖^2 =
    ‖a j true‖^2 + if j = 0 then 0 else ‖a j false‖^2 := by
  by_cases hj : j = 0
  · simp only [pair, if_pos hj, norm_smul, hd.norm_eq_one, mul_one, add_zero]
  have hp : inner ℂ (a j true • d (j : ℤ)) (a j false • d (-(j : ℤ))) = 0 := by
    rw [inner_smul_left, inner_smul_right,
      hd.inner_eq_zero (show (j : ℤ) ≠ -(j : ℤ) by omega), mul_zero, mul_zero]
  rw [pair, if_neg hj, if_neg hj, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hp]
  simp only [norm_smul, hd.norm_eq_one, mul_one, sq]

end

def frequency (j : ℕ) (s : Bool) : ℤ := if s then (j : ℤ) else -(j : ℤ)
def oscillator (j : ℕ) (s : Bool) (θ : ℝ) : ℂ :=
  Complex.exp ((frequency j s : ℂ) * θ * Complex.I)

def phase (j : ℕ) (s : Bool) (y : ℂ) :=
  outgoingFactor * (Complex.I ^ j)⁻¹ * oscillator j s (-y.arg)

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem phase_bound (j : ℕ) (s : Bool) (y : ℂ) : ‖phase j s y‖ ≤ 2 := by
  have ho : ‖oscillator j s (-y.arg)‖ = 1 := by
    rw [oscillator, show (frequency j s : ℂ) * ↑(-y.arg) =
      ((frequency j s * (-y.arg) : ℝ) : ℂ) by push_cast <;> rfl]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [phase, norm_mul, ho, mul_one, norm_mul, norm_inv, norm_pow, Complex.norm_I,
    one_pow, inv_one, mul_one]
  exact outgoingFactor_le.trans (by norm_num)

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem phase_measurable (j : ℕ) (s : Bool) : Measurable (phase j s) :=
  measurable_const.mul ((measurable_const.mul
    Complex.measurable_arg.neg.complex_ofReal).mul measurable_const).cexp

/-- This equality includes the phase of the negative-order Bessel function. -/
-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem incident_monomial (j : ℕ) (s : Bool) (u θ : ℝ) :
    (∫ t in (0 : ℝ)..2 * π,
      Complex.exp (((u * Real.cos (t - θ) : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((frequency j s : ℂ) * t * Complex.I)) / ((2 * π : ℝ) : ℂ) =
    Complex.I ^ j * J j u * oscillator j s θ := by
  rw [jacobi_anger, oscillator]
  cases s
  · rw [show frequency j false = -(j : ℤ) by rfl, negative_order, zpow_neg, zpow_natCast,
      zpow_natCast, ← Complex.I_sq, pow_right_comm]
    have hn : Complex.I ^ j ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    field_simp
  · simp [frequency]

/-- Product of the outgoing phase at the source and the angular mode at the target. -/
def weight (j : ℕ) (s : Bool) (x y : ℂ) :=
  phase j s y * (Complex.I ^ j * oscillator j s x.arg)

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem combine_angles (j : ℕ) (x y : ℂ) :
    kernelAngle j x y = if j = 0 then weight j true x y
      else weight j true x y + weight j false x y := by
  have he (s : Bool) : weight j s x y =
      outgoingFactor * Complex.exp ((frequency j s : ℂ) * ↑(x.arg - y.arg) * Complex.I) := by
    have hn : Complex.I ^ j ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hp : oscillator j s (-y.arg) * oscillator j s x.arg =
        Complex.exp ((frequency j s : ℂ) * ↑(x.arg - y.arg) * Complex.I) := by
      rw [oscillator, oscillator, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [weight, phase, ← hp]
    field_simp
  by_cases hj : j = 0
  · subst j
    simp [kernelAngle, angularPair, he, frequency]
  · simp only [kernelAngle, angularPair, if_neg hj, he, frequency, Bool.false_eq_true,
      if_true, if_false, Int.cast_neg, Int.cast_natCast, Complex.ofReal_sub]
    rw [show (j : ℂ) * Complex.I * (↑y.arg - ↑x.arg) =
        -(j : ℂ) * (↑x.arg - ↑y.arg) * Complex.I by ring,
      show -(-(j : ℂ) * (↑x.arg - ↑y.arg) * Complex.I) =
        (j : ℂ) * (↑x.arg - ↑y.arg) * Complex.I by ring]
    ring

#print axioms pair_orth
#print axioms pair_norm
#print axioms phase_bound
#print axioms phase_measurable
#print axioms incident_monomial
#print axioms combine_angles
end Helmholtz.Continuation.GrafDensity
end
