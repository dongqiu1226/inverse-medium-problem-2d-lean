import Mathlib

/-! Lemma 5.9, lines 3030–3035. Finite Newton interpolation on an orbit.
Only finitely many forward images are used to evaluate a fractional iterate. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


variable {Ω : Type*}

def diffOp (T : Ω → Ω) (f : Ω → ℂ) : Ω → ℂ := fun x ↦ f (T x) - f x

def newton : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => newton n * (Polynomial.X - Polynomial.C (n:ℂ)) *
      Polynomial.C (((n:ℂ)+1)⁻¹)

theorem newton_eval (n : ℕ) (z : ℂ) :
    (newton (n+1)).eval z = (newton n).eval z * (z-n) * ((n:ℂ)+1)⁻¹ := by
  simp only [newton,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]

theorem newton_shift (n : ℕ) (z : ℂ) :
    (newton (n+1)).eval (z+1) = (newton (n+1)).eval z + (newton n).eval z := by
  induction n with
  | zero => simp [newton]
  | succ n ih =>
    rw [newton_eval,newton_eval (n+1) z,ih,newton_eval n z,Nat.cast_add,Nat.cast_one]
    have h : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have h' : (n:ℂ)+1+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n+1))
    field_simp
    ring

theorem newton_zero (n : ℕ) : (newton (n+1)).eval 0 = 0 := by
  induction n with
  | zero => simp [newton]
  | succ n ih => rw [newton_eval,ih,zero_mul,zero_mul]

def interpolant (T : Ω → Ω) (f : Ω → ℂ) (x : Ω) : ℕ → ℂ[X]
  | 0 => Polynomial.C (f x)
  | n+1 => interpolant T f x n +
      newton (n+1) * Polynomial.C (((diffOp T)^[n+1]) f x)

theorem interpolant_zero (T : Ω → Ω) (f : Ω → ℂ) (x : Ω) (n : ℕ) :
    (interpolant T f x n).eval 0 = f x := by
  induction n with
  | zero => simp [interpolant]
  | succ n ih => simp [interpolant,ih,newton_zero]

theorem interpolant_shift (T : Ω → Ω) (f : Ω → ℂ) (x : Ω) (n : ℕ) (z : ℂ) :
    (interpolant T f x (n+1)).eval (z+1) = (interpolant T f x (n+1)).eval z +
      (interpolant T (diffOp T f) x n).eval z := by
  induction n with
  | zero => simp [interpolant,newton]; ring
  | succ n ih =>
    have step (g : Ω → ℂ) (k : ℕ) :
        interpolant T g x (k+1) = interpolant T g x k +
          newton (k+1) * Polynomial.C (((diffOp T)^[k+1]) g x) := by
      rw [interpolant]
    rw [step f (n+1),Polynomial.eval_add,ih,
      Polynomial.eval_add,Polynomial.eval_mul,newton_shift,
      step (diffOp T f) n]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    rw [Function.iterate_succ_apply (diffOp T) (n+1)]
    ring

theorem newton_orbit (T : Ω → Ω) (f : Ω → ℂ) (n : ℕ)
    (h : ((diffOp T)^[n+1]) f = 0) (x : Ω) (j : ℕ) :
    (interpolant T f x n).eval (j:ℂ) = f ((T^[j]) x) := by
  induction n generalizing f j with
  | zero =>
    induction j with
    | zero => simp [interpolant]
    | succ j ih =>
      have hs : f (T ((T^[j]) x)) - f ((T^[j]) x) = 0 := congrFun h ((T^[j]) x)
      rw [Function.iterate_succ_apply',sub_eq_zero.mp hs]
      simpa only [interpolant,Polynomial.eval_C] using ih
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    induction j with
    | zero => simp [interpolant_zero]
    | succ j hj =>
      rw [Nat.cast_succ,interpolant_shift,hj,ih _ h,Function.iterate_succ_apply']
      unfold diffOp
      ring

#print axioms newton_eval
#print axioms newton_shift
#print axioms newton_zero
#print axioms interpolant_zero
#print axioms interpolant_shift
#print axioms newton_orbit
end Helmholtz.Concentration.MetricPair
end
