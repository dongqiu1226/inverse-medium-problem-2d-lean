import CnMomentBounds

/-!
Appendix A, lines 2792–2800. Instead of an infinite product of losses, absorb the polynomial factor into a single invariant 16 H n⁴ X_n ≤ Q^n for dyadic n.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

def reaction (A r : ℝ) (n : ℕ) := 2*A*(n:ℝ)^2*r^4
def overhead (A r : ℝ) := 128*A^4*r^8
def exponent (A : ℝ) := 6144*A^6+2+2*A^2
def ceiling (A r : ℝ) := Real.exp (exponent A*r^4)

variable {A r T : ℝ} {f : ℝ → ℝ} {n : ℕ}

theorem reaction_ge (hA : 1 ≤ A) (hr : 1 ≤ r) (hn : 1 ≤ n) :
    1 ≤ reaction A r n := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num : (1:ℝ) ≤ 2) hA) (one_le_pow₀ h₁)) (one_le_pow₀ hr)

theorem overhead_ge (hA : 1 ≤ A) (hr : 1 ≤ r) : 1 ≤ overhead A r :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num : (1:ℝ) ≤ 128) (one_le_pow₀ hA)) (one_le_pow₀ hr)

theorem ceiling_ge (A r : ℝ) : 1 ≤ ceiling A r := by
  unfold ceiling exponent
  exact Real.one_le_exp_iff.mpr (by positivity)

theorem base_moment (hA : 1 ≤ A) (hT : T ≤ A) (ht : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (h₀ : f 0 ≤ A)
    (hd : ∀ s ∈ Ioo 0 T, ∃ v, HasDerivAt f v s ∧ v ≤ reaction A r 1*(1+f s)) :
    moment T f ≤ 3*A^2*Real.exp (2*A^2*r^4) := by
  have ha := zero_lt_one.trans_le hA
  let E := Real.exp (2*A^2*r^4)
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hp : 0 < E := Real.exp_pos _
  have hh (s : ℝ) (hs : s ∈ Icc 0 T) : f s ≤ (1+A)*E := by
    apply (le_add_of_nonneg_left zero_le_one).trans
    apply (base_point hc hs hd).trans
    refine mul_le_mul (add_le_add le_rfl h₀) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    simp only [reaction,Nat.cast_one,one_pow,mul_one]
    nlinarith only [mul_le_mul_of_nonneg_left (hs.2.trans hT)
      (show 0 ≤ 2*A*r^4 by positivity)]
  have hi : IntervalIntegrable f volume 0 T :=
    (show ContinuousOn f (uIcc 0 T) by simpa only [uIcc_of_le ht] using hc).intervalIntegrable
  have hu := intervalIntegral.integral_mono_on ht hi intervalIntegrable_const hh
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hu
  rw [moment,mass_interval _ ht]
  have hv : T*(1+A) ≤ 2*A^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hT (show 0 ≤ 1+A by positivity)]
  have h₁ : 1 ≤ A^2*E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) he
  change 1+(∫ s in (0:ℝ)..T, f s) ≤ 3*A^2*E
  nlinarith only [hu,h₁,mul_le_mul_of_nonneg_right hv hp.le]

theorem first_scaled (hA : 1 ≤ A) (hr : 1 ≤ r) (hT : T ≤ A) (ht : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (h₀ : f 0 ≤ A)
    (hd : ∀ s ∈ Ioo 0 T, ∃ v, HasDerivAt f v s ∧ v ≤ reaction A r 1*(1+f s)) :
    16*overhead A r*moment T f ≤ ceiling A r := by
  have h₁ : 6144*A^6 ≤ Real.exp (6144*A^6*r^4) := by
    have h₀' : 1 ≤ r^4 := one_le_pow₀ hr
    linarith [Real.add_one_le_exp (6144*A^6*r^4),
      mul_le_mul_of_nonneg_left h₀' (show 0 ≤ 6144*A^6 by positivity)]
  have h₂ : r^8 ≤ Real.exp (2*r^4) := by
    rw [two_mul,Real.exp_add,← sq,show r^8=(r^4)^2 by ring]
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.add_one_le_exp (r^4)]
  have hh := mul_le_mul h₁ h₂ (by positivity) (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (base_moment hA hT ht hc h₀ hd)
    (show 0 ≤ 16*overhead A r by unfold overhead; positivity)).trans
  calc
    _ = (6144*A^6*r^8)*Real.exp (2*A^2*r^4) := by unfold overhead; ring
    _ ≤ (Real.exp (6144*A^6*r^4)*Real.exp (2*r^4))*Real.exp (2*A^2*r^4) :=
      mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add,← Real.exp_add,ceiling,exponent]
      congr 1
      ring

theorem double_scaled {X Y Q H : ℝ} (hH : 0 ≤ H) (hX : 0 ≤ X)
    (hh : Y ≤ H*(n:ℝ)^4*X^2) (hi : 16*H*(n:ℝ)^4*X ≤ Q^n) :
    16*H*((↑(2*n):ℝ)^4)*Y ≤ Q^(2*n) := by
  apply (mul_le_mul_of_nonneg_left hh (by positivity :
      0 ≤ 16*H*((↑(2*n):ℝ)^4))).trans
  rw [Nat.mul_comm 2 n,pow_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hi 2)
  push_cast
  exact le_of_eq (by ring)

theorem dyadic {X : ℕ → ℝ} {Q H : ℝ} (hH : 1 ≤ H)
    (hn : ∀ n, 1 ≤ n → 0 ≤ X n) (h₁ : 16*H*X 1 ≤ Q)
    (hd : ∀ n : ℕ, 1 ≤ n → X (2*n) ≤ H*(n:ℝ)^4*(X n)^2) (j : ℕ) :
    X (2^j) ≤ Q^(2^j) := by
  have hH' := zero_lt_one.trans_le hH
  have hp (i : ℕ) : 1 ≤ (2:ℕ)^i := one_le_pow₀ (by decide)
  have he (i : ℕ) : 16*H*((↑(2^i:ℕ):ℝ)^4)*X (2^i) ≤ Q^(2^i) := by
    induction i with
    | zero => simpa using h₁
    | succ i ih =>
      rw [pow_succ' (2 : ℕ) i]
      exact double_scaled hH'.le (hn _ (hp i)) (hd _ (hp i)) ih
  have hh : (1:ℝ) ≤ ↑(2^j:ℕ) := by exact_mod_cast hp j
  have hu := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 16) hH)
    (show 1 ≤ (↑(2^j:ℕ):ℝ)^4 from one_le_pow₀ hh)
  exact (le_mul_of_one_le_left (hn _ (hp j)) hu).trans (he j)

#print axioms reaction_ge
#print axioms overhead_ge
#print axioms ceiling_ge
#print axioms base_moment
#print axioms first_scaled
#print axioms double_scaled
#print axioms dyadic

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
