import Helmholtz.P1S6Ladder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Section 6, lines 2390–2423, C. Exact transverse modes of the
strip and phase after a horizontal half turn. -/
noncomputable section
open scoped ContDiff Real
namespace Helmholtz.Instability.P1Strip

def ground (l y : ℝ) := Real.exp (-l * Real.log (Real.cosh y))

def ladder (l : ℝ) : ℕ → ℝ → ℝ
  | 0 => ground l
  | m+1 => raise (l+m+1) (ladder l m)

def mode (q : ℝ) (m : ℕ) := ladder (q-m) m

theorem ground_smooth (l : ℝ) : ContDiff ℝ ∞ (ground l) :=
  (contDiff_const.mul (Real.contDiff_cosh.log (fun y => (Real.cosh_pos y).ne'))).exp

theorem ground_derivative (l y : ℝ) :
    HasDerivAt (ground l) (-l * rho y * ground l y) y := by
  have h := ((((Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne').const_mul (-l)).exp)
  rw [mul_comm]
  exact h

theorem ground_state (l : ℝ) : state l l (ground l) := by
  have h : lower l (ground l) = 0 := by
    funext y
    rw [lower,(ground_derivative l y).deriv,Pi.zero_apply]
    ring
  intro y
  have hh := factor_left l (ground_smooth l) y
  rw [h,raise] at hh
  simp only [deriv_zero,Pi.zero_apply,mul_zero,neg_zero,add_zero] at hh
  linarith

theorem ladder_smooth (l : ℝ) (m : ℕ) : ContDiff ℝ ∞ (ladder l m) := by
  induction m with
  | zero => exact ground_smooth l
  | succ m ih => exact raise_smooth _ ih

theorem ladder_state (l : ℝ) (m : ℕ) : state (l+m) l (ladder l m) := by
  induction m with
  | zero => simpa [ladder] using ground_state l
  | succ m ih =>
    rw [ladder,Nat.cast_succ,← add_assoc]
    apply raise_state (ladder_smooth _ _)
    rwa [add_sub_cancel_right]

theorem mode_state (q : ℝ) (m : ℕ) : state q (q-m) (mode q m) := by
  simpa only [sub_add_cancel] using! ladder_state (q-m) m

theorem ladder_parity (l : ℝ) (m : ℕ) (y : ℝ) :
    ladder l m (-y) = (-1:ℝ)^m * ladder l m y := by
  induction m generalizing y with
  | zero => simp [ladder,ground]
  | succ m ih =>
    rw [ladder,raise_parity _ _ (ladder_smooth l m) ih,pow_succ]
    ring

theorem ladder_nonzero (l : ℝ) (hl : 0 < l) (m : ℕ) :
    ∃ y, ladder l m y ≠ 0 := by
  induction m with
  | zero => exact ⟨0,(Real.exp_pos _).ne'⟩
  | succ m ih =>
    obtain ⟨y,hy⟩ := ih
    by_contra! hn
    have he : raise (l+m+1) (ladder l m) = 0 := funext hn
    have h := factor_right (l+m+1) (ladder_smooth l m) y
    rw [he,add_sub_cancel_right,ladder_state l m y,lower] at h
    simp only [deriv_zero,Pi.zero_apply,mul_zero,zero_add] at h
    have hpos : 0 < (l+m+1)^2-l^2 := by
      rw [sq_sub_sq]
      exact mul_pos (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) m)])
    exact mul_ne_zero hpos.ne' hy (by linarith)

def beam (q : ℝ) (m : ℕ) (x y : ℝ) :=
  Complex.exp ((((q-m)*x:ℝ):ℂ)*Complex.I) * mode q m y

theorem beam_half (q : ℝ) (m : ℕ) (x y : ℝ) :
    beam q m (x+π) (-y) =
      (-Complex.I * Complex.exp (((q+1/2:ℝ):ℂ)*π*Complex.I)) * beam q m x y := by
  have he : Complex.exp ((((q-m)*(x+π):ℝ):ℂ)*Complex.I) =
      Complex.exp ((((q-m)*x:ℝ):ℂ)*Complex.I) *
        Complex.exp (((q+1/2:ℝ):ℂ)*π*Complex.I) *
        (-1:ℂ)^m * (-Complex.I) := by
    rw [show (((q-m)*(x+π):ℝ):ℂ)*Complex.I =
      (((q-m)*x:ℝ):ℂ)*Complex.I + (((q+1/2:ℝ):ℂ)*π*Complex.I) +
        (m:ℂ)*(-((π:ℂ)*Complex.I)) + -((π:ℂ)/2*Complex.I) by push_cast; ring,
      Complex.exp_add,Complex.exp_add,Complex.exp_add,Complex.exp_nat_mul,
      Complex.exp_neg_pi_mul_I,Complex.exp_neg,Complex.exp_pi_div_two_mul_I,Complex.inv_I]
  rw [beam,beam,he,mode,ladder_parity]
  rw [show ((((-1:ℝ)^m * ladder (q-m) m y:ℝ)):ℂ) =
    (-1:ℂ)^m * (ladder (q-m) m y:ℂ) by push_cast; rfl]
  have hp : (-1:ℂ)^m * (-1:ℂ)^m = 1 := by rw [← mul_pow]; simp
  linear_combination (-Complex.I * Complex.exp (((q+1/2:ℝ):ℂ)*π*Complex.I) *
    Complex.exp ((((q-m)*x:ℝ):ℂ)*Complex.I) * (ladder (q-m) m y:ℂ)) * hp

#print axioms ground_smooth
#print axioms ground_derivative
#print axioms ground_state
#print axioms ladder_smooth
#print axioms ladder_state
#print axioms mode_state
#print axioms ladder_parity
#print axioms ladder_nonzero
#print axioms beam_half
end Helmholtz.Instability.P1Strip
