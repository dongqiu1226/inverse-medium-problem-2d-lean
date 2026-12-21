import Mathlib

/-!
source/main.tex L514–530. Bessel J is *defined* by the integer-order
Fourier integral, DLMF 10.9.2. We derive the exact Jacobi–Anger coefficient
and the real-argument case of 10.14.4 directly from that definition.
No recursive equation or differential equation for J is assumed.
The estimate for Hankel functions takes the order recurrence and two
low-order bounds as inputs.
-/
noncomputable section

open MeasureTheory
open scoped Real Topology

namespace Helmholtz.Bessel

def wave (j : ℤ) (u t : ℝ) : ℂ :=
  Complex.exp (((u * Real.sin t - j * t : ℝ) : ℂ) * Complex.I)

def J (j : ℤ) (u : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..2 * π, wave j u t) / ((2 * π : ℝ) : ℂ)

theorem wave_norm (j : ℤ) (u t : ℝ) : ‖wave j u t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_periodic (j : ℤ) (u : ℝ) : Function.Periodic (wave j u) (2 * π) := by
  intro t
  unfold wave
  rw [Real.sin_add_two_pi]
  have e : ((u * Real.sin t - j * (t + 2 * π) : ℝ) : ℂ) * Complex.I =
      ((u * Real.sin t - j * t : ℝ) : ℂ) * Complex.I -
        (j : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [e, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- Reflection about an arbitrary angle preserves the integral over one period. -/
theorem reflected_integral (j : ℤ) (u a : ℝ) :
    (∫ t in (0 : ℝ)..2 * π, wave j u (a - t)) =
      ∫ t in (0 : ℝ)..2 * π, wave j u t := by
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  simpa only [sub_add_cancel, zero_add] using
    (wave_periodic j u).intervalIntegral_add_eq (a - 2 * π) 0

/-- L519–521. The phase uses cos(t−θ), i.e. x·d = |x| cos(t−θ).
The factors 1/(2π), i^j, and the angular sign are all retained. -/
theorem jacobi_anger (j : ℤ) (u θ : ℝ) :
    (∫ t in (0 : ℝ)..2 * π,
      Complex.exp (((u * Real.cos (t - θ) : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((j : ℂ) * t * Complex.I)) / ((2 * π : ℝ) : ℂ) =
    Complex.I ^ j * J j u * Complex.exp ((j : ℂ) * θ * Complex.I) := by
  have point (t : ℝ) :
      Complex.exp (((u * Real.cos (t - θ) : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((j : ℂ) * t * Complex.I) =
      (Complex.I ^ j * Complex.exp ((j : ℂ) * θ * Complex.I)) *
        wave j u (θ + π / 2 - t) := by
    have hs : Real.sin (θ + π / 2 - t) = Real.cos (t - θ) := by
      rw [show θ + π / 2 - t = π / 2 - (t - θ) by ring, Real.sin_sub,
        Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, sub_zero]
    have hi : Complex.I ^ j = Complex.exp ((j : ℂ) * (π / 2 * Complex.I)) := by
      rw [Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]
    unfold wave
    rw [hs, hi, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [point]
  rw [intervalIntegral.integral_const_mul, reflected_integral]
  unfold J
  ring

theorem negative_order (j : ℤ) (u : ℝ) : J (-j) u = (-1 : ℂ) ^ j * J j u := by
  have point (t : ℝ) : wave (-j) u (π - t) = (-1 : ℂ) ^ j * wave j u t := by
    have hi : (-1 : ℂ) ^ j = Complex.exp ((j : ℂ) * (π * Complex.I)) := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    unfold wave
    rw [Real.sin_pi_sub, hi, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold J
  rw [← reflected_integral (-j) u π]
  simp_rw [point]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem J_le_one (j : ℤ) (u : ℝ) : ‖J j u‖ ≤ 1 := by
  have hπ : 0 < 2 * π := by positivity
  unfold J
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ, div_le_iff₀ hπ]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := wave j u) (a := 0) (b := 2 * π) (C := 1) (fun t _ => (wave_norm j u t).le)
  simpa only [sub_zero, abs_of_pos hπ] using h

def waveU (j : ℤ) (u t : ℝ) : ℂ :=
  wave j u t * ((Real.sin t : ℂ) * Complex.I)

def waveT (j : ℤ) (u t : ℝ) : ℂ :=
  wave j u t * (((u * Real.cos t - j : ℝ) : ℂ) * Complex.I)

def Ju (j : ℤ) (u : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..2 * π, waveU j u t) / ((2 * π : ℝ) : ℂ)

theorem wave_du (j : ℤ) (u t : ℝ) :
    HasDerivAt (fun x => wave j x t) (waveU j u t) u := by
  have hd : HasDerivAt (fun x : ℝ => x * Real.sin t - j * t) (Real.sin t) u := by
    simpa only [one_mul] using
      (((hasDerivAt_id' u).mul_const (Real.sin t)).sub_const ((j : ℝ) * t))
  exact (hd.ofReal_comp.mul_const Complex.I).cexp

theorem wave_dt (j : ℤ) (u t : ℝ) :
    HasDerivAt (wave j u) (waveT j u t) t := by
  have hd : HasDerivAt (fun x : ℝ => u * Real.sin x - j * x) (u * Real.cos t - j) t := by
    have d := ((Real.hasDerivAt_sin t).const_mul u).sub
      ((hasDerivAt_id' t).const_mul (j : ℝ))
    rw [mul_one] at d
    exact d
  exact (hd.ofReal_comp.mul_const Complex.I).cexp

/-- Differentiation in the radial argument is justified by a uniform
integrable majorant, including at x = 0. -/
theorem J_derivative (j : ℤ) (u : ℝ) : HasDerivAt (J j) (Ju j u) u := by
  have hw (x : ℝ) : Continuous (wave j x) := by unfold wave; fun_prop
  have hu : Continuous (waveU j u) := by unfold waveU wave; fun_prop
  have hi : HasDerivAt (fun x => ∫ t in (0 : ℝ)..2 * π, wave j x t)
      (∫ t in (0 : ℝ)..2 * π, waveU j u t) u := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := wave j) (F' := waveU j) (x₀ := u) (s := Set.univ)
      (bound := fun _ => (1 : ℝ)) (μ := volume) (a := 0) (b := 2 * π)
      Filter.univ_mem (Filter.Eventually.of_forall (fun x => (hw x).aestronglyMeasurable))
      ((hw u).intervalIntegrable _ _) hu.aestronglyMeasurable ?_
      intervalIntegrable_const ?_).2
    · filter_upwards with t
      intro _ x _
      rw [waveU, norm_mul, wave_norm, one_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    · filter_upwards with t
      exact fun _ x _ => wave_du j x t
  exact hi.div_const ((2 * π : ℝ) : ℂ)

/-- Pointwise integration-by-parts identity. -/
theorem wave_step (j : ℤ) (u t : ℝ) :
    (u : ℂ) * waveU (j + 1) u t + ((j + 1 : ℤ) : ℂ) * wave (j + 1) u t =
      (u : ℂ) * wave j u t + Complex.I * waveT (j + 1) u t := by
  have phase : wave j u t =
      wave (j + 1) u t * ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) := by
    unfold wave
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [phase, waveU, waveT, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast]
  linear_combination -(wave (j + 1) u t *
    ((u : ℂ) * (Real.cos t : ℂ) - ((j + 1 : ℤ) : ℂ))) * Complex.I_sq

theorem J_recurrence (j : ℤ) (u : ℝ) :
    (u : ℂ) * Ju (j + 1) u + ((j + 1 : ℤ) : ℂ) * J (j + 1) u =
      (u : ℂ) * J j u := by
  have hz : (∫ t in (0 : ℝ)..2 * π, waveT (j + 1) u t) = 0 := by
    have ht : Continuous (waveT (j + 1) u) := by unfold waveT wave; fun_prop
    have e := wave_periodic (j + 1) u 0
    rw [zero_add] at e
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => wave_dt (j + 1) u t) (ht.intervalIntegrable _ _), e, sub_self]
  have h : (∫ t in (0 : ℝ)..2 * π,
        (u : ℂ) * waveU (j + 1) u t + ((j + 1 : ℤ) : ℂ) * wave (j + 1) u t) =
      ∫ t in (0 : ℝ)..2 * π, (u : ℂ) * wave j u t + Complex.I * waveT (j + 1) u t :=
    intervalIntegral.integral_congr (fun t _ => wave_step j u t)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hz, mul_zero, add_zero] at h
  · unfold Ju J
    simp only [← mul_div_assoc, ← add_div, h]
  all_goals
    apply Continuous.intervalIntegrable
    simp only [waveU, waveT, wave]
    fun_prop

theorem J_weighted_derivative (n : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (n + 1) * J ((n : ℤ) + 1) x)
      ((u : ℂ) ^ (n + 1) * J n u) u := by
  have h := (((hasDerivAt_id' u).ofReal_comp).pow (n + 1)).mul
    (J_derivative ((n : ℤ) + 1) u)
  simp only [Pi.pow_apply, Complex.ofReal_one, Nat.add_sub_cancel, mul_one] at h
  have e : ((n + 1 : ℕ) : ℂ) * (u : ℂ) ^ n * J ((n : ℤ) + 1) u +
      (u : ℂ) ^ (n + 1) * Ju ((n : ℤ) + 1) u =
      (u : ℂ) ^ (n + 1) * J n u := by
    have r := J_recurrence n u
    rw [Int.cast_add, Int.cast_one, Int.cast_natCast] at r
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    linear_combination (u : ℂ) ^ n * r
  rw [e] at h
  exact h

theorem J_weighted_integral (n : ℕ) (u : ℝ) :
    (u : ℂ) ^ (n + 1) * J ((n : ℤ) + 1) u =
      ∫ x in (0 : ℝ)..u, (x : ℂ) ^ (n + 1) * J n x := by
  have hc : Continuous (J n) := continuous_iff_continuousAt.mpr fun x =>
    (J_derivative n x).continuousAt
  have hi : Continuous (fun x : ℝ => (x : ℂ) ^ (n + 1) * J n x) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => J_weighted_derivative n x) (hi.intervalIntegrable _ _),
    Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_zero]

theorem power_integral (n : ℕ) (u : ℝ) :
    (∫ x in (0 : ℝ)..u, x ^ (2 * n + 1) / (2 ^ n * (n.factorial : ℝ))) =
    u ^ (n + 1) * ((u / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [intervalIntegral.integral_div, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero,
    show 2 * n + 1 + 1 = (n + 1) + (n + 1) by omega,
    pow_add u (n + 1) (n + 1), Nat.factorial_succ, div_pow]
  push_cast
  rw [pow_succ (2 : ℝ) n]
  field_simp
  <;> ring

/-- DLMF 10.14.4 for nonnegative arguments and natural orders.
The endpoint u=0 is handled without dividing by u. -/
theorem J_factorial (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    ‖J n u‖ ≤ (u / 2) ^ n / (n.factorial : ℝ) := by
  induction n generalizing u with
  | zero => simpa using J_le_one 0 u
  | succ n ih =>
    rw [Nat.cast_succ]
    rcases hu.eq_or_lt with e | h
    · subst u
      have r := J_recurrence n 0
      rw [Complex.ofReal_zero, zero_mul, zero_mul, zero_add] at r
      have hn : (((n : ℤ) + 1 : ℤ) : ℂ) ≠ 0 := by
        rw [Int.cast_add, Int.cast_one, Int.cast_natCast]
        exact_mod_cast Nat.succ_ne_zero n
      rw [(mul_eq_zero.mp r).resolve_left hn, norm_zero]
      positivity
    · apply le_of_mul_le_mul_left _ (pow_pos h (n + 1))
      rw [← power_integral]
      have hn : ‖(u : ℂ) ^ (n + 1)‖ = u ^ (n + 1) := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
      rw [← hn, ← norm_mul, J_weighted_integral]
      apply intervalIntegral.norm_integral_le_of_norm_le h.le
      · filter_upwards with x
        intro hx
        have hx₀ : 0 < x := hx.1
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx₀]
        calc
          _ ≤ x ^ (n + 1) * ((x / 2) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (ih x hx₀.le) (pow_pos hx₀ _).le
          _ = _ := by
            rw [show 2 * n + 1 = n + 1 + n by omega, pow_add x (n + 1) n,
              div_pow, div_div, ← mul_div_assoc]
      · apply Continuous.intervalIntegrable
        fun_prop

theorem J_factorial_abs (j : ℤ) (u : ℝ) (hu : 0 ≤ u) :
    ‖J j u‖ ≤ (u / 2) ^ j.natAbs / (j.natAbs.factorial : ℝ) := by
  rcases le_total 0 j with hj | hj
  · simpa only [Int.natCast_natAbs, abs_of_nonneg hj] using J_factorial j.natAbs u hu
  · have h := J_factorial j.natAbs u hu
    rw [Int.natCast_natAbs, abs_of_nonpos hj, negative_order, norm_mul, norm_zpow,
      norm_neg, norm_one, one_zpow, one_mul] at h
    exact h


/-- A two-step majorization, with a target order j held fixed while
the induction runs. No assumption is needed for orders above j. -/
theorem recurrence_majorant (H : ℕ → ℂ) (j : ℕ) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 1 ≤ r) (h₀ : ‖H 0‖ ≤ C) (h₁ : ‖H 1‖ ≤ C)
    (step : ∀ m : ℕ, m + 2 ≤ j →
      ‖H (m + 2)‖ ≤ (r - 1) * ‖H (m + 1)‖ + ‖H m‖) :
    ‖H j‖ ≤ C * r ^ j := by
  have aux (n : ℕ) (hn : n ≤ j) : ‖H n‖ ≤ C * r ^ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simpa using h₀
      | succ n =>
        cases n with
        | zero => simpa using h₁.trans (le_mul_of_one_le_right hC hr)
        | succ m =>
          have hleft := ih m (by omega) (by omega)
          have hright := ih (m + 1) (by omega) (by omega)
          have hr₀ : 0 ≤ r := zero_le_one.trans hr
          have mono : C * r ^ m ≤ C * r ^ (m + 1) := by
            rw [pow_succ, ← mul_assoc]
            exact le_mul_of_one_le_right (by positivity) hr
          calc
            _ ≤ _ := step m hn
            _ ≤ (r - 1) * (C * r ^ (m + 1)) + C * r ^ (m + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr hr))
                (hleft.trans mono)
            _ = C * r ^ (m + 2) := by rw [pow_succ r (m + 1)]; ring
  exact aux j le_rfl

/-- L525–528. DLMF 10.6.1 is used as an explicit recurrence hypothesis.
Uniformity in t comes solely from the two initial bounds. -/
theorem hankel_order (H : ℕ → ℂ) {t C : ℝ} (ht : 0 < t)
    (h₀ : ‖H 0‖ ≤ C) (h₁ : ‖H 1‖ ≤ C)
    (recurrence : ∀ m : ℕ, H (m + 2) =
      ((2 * (m + 1 : ℝ) / t : ℝ) : ℂ) * H (m + 1) - H m) (j : ℕ) :
    ‖H j‖ ≤ C * (1 + 2 * (j : ℝ) / t) ^ j := by
  apply recurrence_majorant H j ((norm_nonneg _).trans h₀)
    (le_add_of_nonneg_right (by positivity)) h₀ h₁
  intro m hm
  have h : (m : ℝ) + 1 ≤ j := by exact_mod_cast (show m + 1 ≤ j by omega)
  rw [recurrence]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfrac : 2 * ((m : ℝ) + 1) / t ≤ 1 + 2 * (j : ℝ) / t - 1 := by
    rw [add_sub_cancel_left]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  exact add_le_add (mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)) le_rfl

#print axioms wave_norm
#print axioms wave_periodic
#print axioms reflected_integral
#print axioms jacobi_anger
#print axioms negative_order
#print axioms J_le_one
#print axioms wave_du
#print axioms wave_dt
#print axioms J_derivative
#print axioms wave_step
#print axioms J_recurrence
#print axioms J_weighted_derivative
#print axioms J_weighted_integral
#print axioms power_integral
#print axioms J_factorial
#print axioms J_factorial_abs
#print axioms recurrence_majorant
#print axioms hankel_order

end Helmholtz.Bessel

end
