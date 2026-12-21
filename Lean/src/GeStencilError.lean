import GeDifferenceStencil

/-!
Section 5, lines 1548–1555. Classification C.
Error accounting for the one-sided difference. The coefficient
depends only on the integer and Hölder orders.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

open Helmholtz.Concentration.BTwo.Ge

def maskCost (m : ℝ) : ℕ → ℝ
  | 0 => 2^m + 1
  | n+1 => (2^(n+2) + 2^m)*maskCost m n

theorem maskCost_pos (m : ℝ) (n : ℕ) : 0 < maskCost m n := by
  induction n with
  | zero => unfold maskCost; positivity
  | succ n ih => rw [maskCost]; positivity

theorem mask_error {m H : ℝ} {g : ℝ → ℝ} (hg : ∀ t : ℝ, 0 < t → |g t| ≤ H*t^m)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    |mask n g t| ≤ maskCost m n * H*t^m := by
  induction n generalizing t with
  | zero =>
    rw [mask,maskCost]
    refine (abs_sub _ _).trans ((add_le_add (hg _ (by positivity : 0 < 2*t))
      (hg _ ht)).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num) ht.le]
    ring
  | succ n ih =>
    rw [mask,maskCost]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(n+2))]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih ht) (by positivity))
      (ih (by positivity : 0 < 2*t))).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) ht.le]
    ring

theorem mask_at_one {β H : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hb : 0 < β) (hh : 0 ≤ H) (hc : ContDiff ℝ (n+1 : ℕ) f)
    (hd : ∀ t : ℝ, 0 ≤ t →
      |iteratedDeriv (n+1) f t - iteratedDeriv (n+1) f 0| ≤ H*t^β) :
    |deriv f 0| ≤ |mask n f 1| + maskCost (((n+1:ℕ):ℝ)+β) n * H := by
  have hg (t : ℝ) (ht : 0 < t) :
      |lineRemainder f (n+1) t| ≤ H*t^(((n+1:ℕ):ℝ)+β) :=
    holder_taylor ht hb hh (fun s _ ↦ NearC.of_contDiff hc s)
      (fun s hs ↦ hd s hs.1)
  have he := mask_error hg n zero_lt_one
  rw [Real.one_rpow,mul_one] at he
  unfold lineRemainder at he
  rw [mask_sub,mask_taylor,mul_one] at he
  have h₀ := gain_lower n
  have h₁ := le_mul_of_one_le_left (abs_nonneg (deriv f 0)) h₀
  rw [← abs_of_nonneg (zero_le_one.trans h₀),← abs_mul] at h₁
  have h₂ := abs_sub (mask n f 1) (mask n f 1 - gain n*deriv f 0)
  rw [sub_sub_cancel] at h₂
  exact h₁.trans (h₂.trans (add_le_add le_rfl he))

theorem point_square {a b c : ℝ} (h : |a| ≤ |b| + c) :
    a^2 ≤ 2*b^2 + 2*c^2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_abs a,sq_abs b,sq_nonneg (|b|-c)]

#print axioms maskCost_pos
#print axioms mask_error
#print axioms mask_at_one
#print axioms point_square
end Helmholtz.Simple.PhaseLift.Single
end
