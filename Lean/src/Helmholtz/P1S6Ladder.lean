import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Section 6, lines 2390–2423, C. Alternative strip calculation.
After rescaling depth by λ the transverse Pöschl–Teller operator
factors into first-order operators. -/
noncomputable section
open scoped ContDiff
namespace Helmholtz.Instability.P1Strip

def rho (y : ℝ) := Real.sinh y / Real.cosh y
def index (y : ℝ) := 1 / Real.cosh y ^ 2

theorem rho_smooth : ContDiff ℝ ∞ rho :=
  Real.contDiff_sinh.div Real.contDiff_cosh (fun x => (Real.cosh_pos x).ne')

theorem rho_derivative (y : ℝ) : HasDerivAt rho (index y) y := by
  have h := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
  simpa only [index,← sq,Real.cosh_sq_sub_sinh_sq] using! h

theorem rho_index (y : ℝ) : rho y ^ 2 + index y = 1 := by
  rw [rho,index,div_pow,← add_div]
  exact (div_eq_iff (pow_ne_zero 2 (Real.cosh_pos y).ne')).mpr (by
    rw [one_mul]
    exact (sub_eq_iff_eq_add'.mp (Real.cosh_sq_sub_sinh_sq y)).symm)

def lower (q : ℝ) (f : ℝ → ℝ) (y : ℝ) := deriv f y + q * rho y * f y
def raise (q : ℝ) (f : ℝ → ℝ) (y : ℝ) := -deriv f y + q * rho y * f y
def transverse (q : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  -deriv (deriv f) y - q*(q+1)*index y*f y

variable {f : ℝ → ℝ}

theorem derivative_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.iterate_deriv 1 hf

theorem raise_smooth (q : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (raise q f) :=
  ((derivative_smooth hf).neg).add ((contDiff_const.mul rho_smooth).mul hf)

theorem lower_smooth (q : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lower q f) :=
  (derivative_smooth hf).add ((contDiff_const.mul rho_smooth).mul hf)

theorem factor_left (q : ℝ) (hf : ContDiff ℝ ∞ f) (y : ℝ) :
    raise q (lower q f) y = transverse q f y + q^2*f y := by
  have hd : HasDerivAt (lower q f) (deriv (deriv f) y +
      (q * index y * f y + q * rho y * deriv f y)) y :=
    (((derivative_smooth hf).differentiable (by simp) y).hasDerivAt).add
      (((rho_derivative y).const_mul q).mul (hf.differentiable (by simp) y).hasDerivAt)
  rw [raise,hd.deriv,lower,transverse]
  linear_combination q^2 * f y * rho_index y

theorem factor_right (q : ℝ) (hf : ContDiff ℝ ∞ f) (y : ℝ) :
    lower q (raise q f) y = transverse (q-1) f y + q^2*f y := by
  have hd : HasDerivAt (raise q f) (-deriv (deriv f) y +
      (q * index y * f y + q * rho y * deriv f y)) y :=
    (((derivative_smooth hf).differentiable (by simp) y).hasDerivAt).neg.add
      (((rho_derivative y).const_mul q).mul (hf.differentiable (by simp) y).hasDerivAt)
  rw [lower,hd.deriv,raise,transverse]
  linear_combination q^2 * f y * rho_index y

def state (q l : ℝ) (f : ℝ → ℝ) := ∀ y, transverse q f y = -(l^2)*f y

theorem raise_const (q a : ℝ) (hf : ContDiff ℝ ∞ f) (y : ℝ) :
    raise q (fun t => a * f t) y = a * raise q f y := by
  unfold raise
  rw [((hf.differentiable (by simp) y).hasDerivAt.const_mul a).deriv]
  ring

theorem raise_state {q l : ℝ} (hf : ContDiff ℝ ∞ f) (hs : state (q-1) l f) :
    state q l (raise q f) := by
  have he : lower q (raise q f) = fun y => (q^2-l^2)*f y := by
    funext y
    rw [factor_right q hf,hs y]
    ring
  intro y
  have h := factor_left q (raise_smooth q hf) y
  rw [he,raise_const _ _ hf] at h
  rw [← add_left_inj (q^2*raise q f y),← h]
  ring

theorem raise_parity (q c : ℝ) (hf : ContDiff ℝ ∞ f) (he : ∀ y, f (-y) = c*f y)
    (y : ℝ) : raise q f (-y) = -c*raise q f y := by
  have h₁ := (hf.differentiable (by simp) (-y)).hasDerivAt.comp y (hasDerivAt_id' y).neg
  have h₂ := ((hf.differentiable (by simp) y).hasDerivAt.const_mul c)
  have hh : deriv f (-y)*(-1) = c*deriv f y := h₁.unique (by
    simpa only [Function.comp_def,he] using! h₂)
  unfold raise rho
  rw [he,Real.sinh_neg,Real.cosh_neg]
  linear_combination hh

#print axioms derivative_smooth
#print axioms raise_const
#print axioms raise_state
#print axioms raise_parity
#print axioms rho_smooth
#print axioms rho_derivative
#print axioms rho_index
#print axioms raise_smooth
#print axioms lower_smooth
#print axioms factor_left
#print axioms factor_right
end Helmholtz.Instability.P1Strip
