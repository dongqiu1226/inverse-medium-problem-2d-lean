import Helmholtz.Concentration

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Differentiate a path of formal complex polynomials coefficient by
coefficient. This avoids any choice of a norm on the polynomial ring.
-/
noncomputable section
namespace Helmholtz.P1Flow
open Polynomial Helmholtz.Concentration
set_option maxHeartbeats 800000

def JetDeriv (f : ℝ → ℂ[X]) (d : ℂ[X]) (s : ℝ) :=
  ∀ j : ℕ, HasDerivAt (fun t => (f t).coeff j) (d.coeff j) s

variable {f g : ℝ → ℂ[X]} {d e : ℂ[X]} {s : ℝ}

theorem JetDeriv.const (p : ℂ[X]) (s : ℝ) : JetDeriv (fun _ => p) 0 s := by
  intro j
  simpa using hasDerivAt_const s (p.coeff j)

theorem JetDeriv.lift {a : ℝ → ℂ} {b : ℂ} (h : HasDerivAt a b s) :
    JetDeriv (fun t => C (a t)) (C b) s := by
  intro j
  by_cases hj : j = 0
  · simpa [hj] using h
  simpa [coeff_C,hj] using hasDerivAt_const s (0:ℂ)

theorem JetDeriv.mul (hf : JetDeriv f d s) (hg : JetDeriv g e s) :
    JetDeriv (fun t => f t * g t) (d*g s + f s*e) s := by
  intro j
  simp only [coeff_add,coeff_mul,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hf k.1).mul (hg k.2)

theorem JetDeriv.sum {ι : Type*} {A : ι → ℝ → ℂ[X]} {B : ι → ℂ[X]} {S : Finset ι}
    (h : ∀ i ∈ S, JetDeriv (A i) (B i) s) :
    JetDeriv (fun t => ∑ i ∈ S, A i t) (∑ i ∈ S, B i) s := by
  intro j
  simp only [Polynomial.finsetSum_coeff]
  exact HasDerivAt.fun_sum fun i hi => h i hi j

theorem JetDeriv.pow (hf : JetDeriv f d s) (n : ℕ) :
    JetDeriv (fun t => (f t)^n) ((n : ℂ[X])*(f s)^(n-1)*d) s := by
  induction n with
  | zero => simpa using JetDeriv.const 1 s
  | succ n ih =>
    have h := ih.mul hf
    have h1 : (n : ℂ[X])*(f s)^(n-1)*d*f s + (f s)^n*d =
        ((n+1:ℕ) : ℂ[X])*(f s)^(n+1-1)*d := by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]; ring
    rw [h1] at h
    simpa only [pow_succ] using h

theorem JetDeriv.correction {a : ℝ → ℕ → ℂ} {b : ℕ → ℂ} {J : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ J → HasDerivAt (fun t => a t j) (b j) s) :
    JetDeriv (fun t => Helmholtz.Concentration.correction J (a t))
      (Helmholtz.Concentration.correction J b) s := by
  unfold Helmholtz.Concentration.correction
  apply JetDeriv.sum
  intro i hi
  replace hi := Finset.mem_range.mp hi
  simpa using (JetDeriv.lift (h (i+1) (by omega) (by omega))).mul
    (JetDeriv.const (X^(i+1)) s)

#print axioms JetDeriv.const
#print axioms JetDeriv.lift
#print axioms JetDeriv.mul
#print axioms JetDeriv.sum
#print axioms JetDeriv.pow
#print axioms JetDeriv.correction
end Helmholtz.P1Flow
end
