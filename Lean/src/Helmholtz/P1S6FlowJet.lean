import Helmholtz.P1S6Gronwall

/-! Lemma 6.3, lines 2513–2555. Class C. All flow jets have polynomial loss in N. The coefficient of the exponential is independent of N. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def degree (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => L + degree L n * (n+1)

def coeff (C K T : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => coeff C K T n +
    (C + tailCost n * C * coeff C K T n ^ (n+1)) * Real.exp (K*T)

variable {L n : ℕ} {C K T N : ℝ}

theorem coeff_one (hC : 0 ≤ C) (K T : ℝ) (n : ℕ) : 1 ≤ coeff C K T n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hd := zero_le_one.trans ih
    have hy := tail_nonneg n
    rw [coeff]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem degree_step (L n : ℕ) : degree L n ≤ degree L (n+1) := by
  rw [degree,Nat.mul_succ]
  omega

theorem combine (hC : 0 ≤ C) (hN : 1 ≤ N) (L n : ℕ) (K T : ℝ) :
    let D := coeff C K T n * N^degree L n
    let Y := C*N^L
    D + (Y + tailCost n * Y * D^(n+1)) * Real.exp (K*T)
      ≤ coeff C K T (n+1) * N^degree L (n+1) := by
  dsimp only
  have hd := zero_le_one.trans (coeff_one hC K T n)
  rw [coeff,add_mul _ _ (N^degree L (n+1))]
  refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (degree_step L n)) hd) ?_
  rw [mul_right_comm _ (Real.exp _) _, add_mul _ _ (N^degree L (n+1))]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by rw [degree]; omega)) hC) ?_
  rw [degree,pow_add N L,pow_mul N,mul_pow]
  exact le_of_eq (by ring)

theorem flow_jet {f : ℝ → E → F} {g : F → F} {x : E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ g)
    (ode : ∀ t y, HasDerivAt (fun s => f s y) (g (f t y)) t)
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (init : ∀ i, i < n → ‖iteratedFDeriv ℝ (i+1) (f 0) x‖ ≤ C*N^L)
    (jac : ∀ t ∈ Icc 0 T, ‖fderiv ℝ g (f t x)‖ ≤ K)
    (force : ∀ t ∈ Icc 0 T, ∀ i, i < n → ‖iteratedFDeriv ℝ (i+1) g (f t x)‖ ≤ C*N^L) :
    ∀ t ∈ Icc 0 T, ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (f t) x‖ ≤
      coeff C K T n * N^degree L n := by
  induction n with
  | zero => intro t ht i hi hi';omega
  | succ n ih =>
    have hs := ih (fun i hi => init i (by omega)) (fun s h i hi => force s h i (by omega))
    have hn := zero_le_one.trans hN
    have hd := one_le_mul_of_one_le_of_one_le (coeff_one hC K T n)
      (one_le_pow₀ (n:=degree L n) hN)
    have hD := zero_le_one.trans hd
    have hY := mul_nonneg hC (pow_nonneg hn L)
    have hy := mul_nonneg (mul_nonneg (tail_nonneg n) hY) (pow_nonneg hD (n+1))
    intro t ht i hi hi'
    apply le_trans _ (combine hC hN L n K T)
    rcases Nat.eq_or_lt_of_le hi' with e|l
    · subst i
      refine (bound_step hf hg ode hK hY hD (init n (by omega)) jac ?_ ?_ t ht).trans
        (le_add_of_nonneg_left hD)
      · exact fun s h j hj => force s h j (by omega)
      · intro s h j hj hj'
        exact (hs s h j hj hj').trans (le_self_pow₀ hd (by omega))
    · exact (hs t ht i hi (by omega)).trans (le_add_of_nonneg_right
        (mul_nonneg (add_nonneg hY hy) (Real.exp_pos _).le))

#print axioms degree
#print axioms coeff
#print axioms coeff_one
#print axioms degree_step
#print axioms combine
#print axioms flow_jet
end Helmholtz.Instability.P1Flow

