import Helmholtz.P1ModeBound
import Helmholtz.P1Corrections

/-! Section 6.2, lines 2345–2388. Insert the finite division algorithm
directly into the nonzero Fourier-mode table. The two errors arising
from cutting a symbol to the cone and from quantizing the commutator
are accounted for separately. Neither is multiplied by an inverse of
the zero Fourier mode. -/
noncomputable section
namespace Helmholtz.Instability.P1Off.WFC1
open P1Shift

variable {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [AddCommGroup S]
    (P : Op X) (Z : ℤ → S →+ Op X) (F A : ℤ → S →+ S) (H : ℤ → S → S)
    (rep : ℤ → Op X → S) (d : ℕ → S → ℝ) (s : ℕ)

def solve (a : ℤ) (R : Op X) : Op X :=
  Z a (correction (F a) (H a) (rep a R) s)

theorem solve_zero (hr : ∀ a, rep a 0 = 0) (hh : ∀ a, H a 0 = 0) (a : ℤ) :
    solve Z F H rep s a 0 = 0 := by
  have he (i : ℕ) : (residual (F a) (H a))^[i] (0:S) = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,P1Shift.residual,hh,map_zero,sub_zero]
  simp only [solve,hr,correction,he,hh,Finset.sum_const_zero,map_zero]

variable {N k K L D T η : ℝ} {r m : ℕ}

theorem symbol_error (a : ℤ) (R : Op X) (x : X)
    (hN : 1 ≤ N) (hk : N^2 ≤ k) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hm : 0+s*r ≤ m)
    (hd : ∀ j f, 0 ≤ d j f) (hA : ∀ f, A a (H a f) = f)
    (hH : ∀ i ≤ m, ∀ f, d i (H a f) ≤ K*d i f)
    (hF : ∀ i ≤ m, ∀ u, d i (A a u - F a u) ≤ (1/k + 1/N)*L*d (i+r) u)
    (hD : d (0+s*r) (rep a R) ≤ D)
    (hZ : ∀ f, ‖Z a f x‖ ≤ T*d 0 f)
    (hrep : ‖Z a (rep a R) x - R x‖ ≤ η)
    (hc : let f := correction (F a) (H a) (rep a R) s
      ‖P (Z a f x) - Z a f (P x) - Z a (F a f) x‖ ≤ η) :
    ‖P (solve Z F H rep s a R x) - solve Z F H rep s a R (P x) - R x‖ ≤
      η + T*((2*L*K)^s * D / N^s) + η := by
  let f := correction (F a) (H a) (rep a R) s
  have he := repeated_step (F a) (A a) (H a) d hN hk hL hK hd hA hH hF 0 s hm (rep a R)
  have herr := (hZ (rep a R - F a f)).trans (mul_le_mul_of_nonneg_left (he.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by positivity))
      (by positivity))) hT)
  rw [map_sub,LinearMap.sub_apply,norm_sub_rev] at herr
  change ‖P (Z a f x) - Z a f (P x) - R x‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Z a (rep a R) x) _).trans ?_
  exact add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (Z a (F a f) x) _).trans
    (add_le_add hc herr)) hrep

#print axioms solve_zero
#print axioms symbol_error
end Helmholtz.Instability.P1Off.WFC1

