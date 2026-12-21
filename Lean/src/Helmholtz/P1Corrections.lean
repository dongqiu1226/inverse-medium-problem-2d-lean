import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 6, lines 2358–2364, C. Explicit finite correction order
with a derivative budget. S denotes the space of local symbols on
the chosen cone. F is the scaled conjugated commutator, A its
principal multiplication operator, H the division step. -/
noncomputable section
namespace Helmholtz.Instability.P1Shift

variable {S : Type*} [AddCommGroup S] (F A : S →+ S) (H : S → S)

def residual (f : S) := f - F (H f)

def correction (f : S) (n : ℕ) := ∑ i ∈ Finset.range n, H ((residual F H)^[i] f)

theorem exact_error (f : S) (n : ℕ) :
    f - F (correction F H f n) = (residual F H)^[n] f := by
  induction n with
  | zero => simp [correction]
  | succ n ih =>
    have hc : correction F H f (n+1) = correction F H f n +
        H ((residual F H)^[n] f) := by rw [correction,correction,Finset.sum_range_succ]
    rw [hc,map_add,← sub_sub,ih,Function.iterate_succ_apply',residual]

variable (d : ℕ → S → ℝ) {N k K L : ℝ} {r m : ℕ}

/-- A first-order error with one h term and one h/μ term. -/
theorem first_step (hN : 1 ≤ N) (hk : N^2 ≤ k) (hL : 0 ≤ L)
    (hd : ∀ j f, 0 ≤ d j f) (hA : ∀ f, A (H f) = f)
    (hH : ∀ i ≤ m, ∀ f, d i (H f) ≤ K*d i f)
    (hF : ∀ i ≤ m, ∀ u, d i (A u - F u) ≤ (1/k + 1/N)*L*d (i+r) u)
    (i : ℕ) (hi : i+r ≤ m) (f : S) :
    d i (residual F H f) ≤ 2*L*K*d (i+r) f / N := by
  have hp : 0 < N := by linarith
  have h₁ : N ≤ k := le_trans (by nlinarith : N ≤ N^2) hk
  have hh := hF i (by omega) (H f)
  rw [hA] at hh
  have h₂ : 1/k+1/N ≤ 2/N := by
    have := one_div_le_one_div_of_le hp h₁
    linarith [show 2/N = 1/N+1/N by ring]
  refine hh.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hL)
    (hd _ _)).trans ?_)
  exact (mul_le_mul_of_nonneg_left (hH (i+r) hi f) (by positivity : 0 ≤ (2/N)*L)).trans_eq
    (by ring)

/-- To bound order j after s divisions one needs only the initial
order j+sr, including all intermediate symbol integrations. -/
theorem repeated_step (hN : 1 ≤ N) (hk : N^2 ≤ k) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hd : ∀ j f, 0 ≤ d j f) (hA : ∀ f, A (H f) = f)
    (hH : ∀ i ≤ m, ∀ f, d i (H f) ≤ K*d i f)
    (hF : ∀ i ≤ m, ∀ u, d i (A u - F u) ≤ (1/k + 1/N)*L*d (i+r) u)
    (j s : ℕ) (hm : j+s*r ≤ m) (f : S) :
    d j (f - F (correction F H f s)) ≤ (2*L*K)^s * d (j+s*r) f / N^s := by
  rw [exact_error]
  induction s generalizing j with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    rw [Nat.succ_mul] at hm
    refine (first_step F A H d hN hk hL hd hA hH hF j (by omega) _).trans ?_
    have hp : 0 < N := by linarith
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ih (j+r) (by omega))
      (by positivity)) hp.le).trans_eq ?_
    rw [show j+r+s*r=j+(s+1)*r by ring,pow_succ,pow_succ]
    ring

theorem order_window (hN : 1 ≤ N) (hk : N^2 ≤ k)
    {J M l s : ℕ} (hj : k ≤ N^J) (hs : J*(M+l) ≤ s) :
    k^l/N^s ≤ 1/k^M := by
  have hp : 0 < N := by linarith
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm,← pow_add]
  refine (pow_le_pow_left₀ hk'.le hj _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hN hs

#print axioms exact_error
#print axioms first_step
#print axioms repeated_step
#print axioms order_window
end Helmholtz.Instability.P1Shift
