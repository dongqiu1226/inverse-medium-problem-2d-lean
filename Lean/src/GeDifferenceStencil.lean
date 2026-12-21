import GeHolderTaylor

/-!
Section 5, lines 1548–1555. Classification C.
A one-sided difference at positive steps avoids point evaluations at
the origin when passing to L² data. Each recursion cancels one more
degree. At no stage is a nonintegral smoothness index rounded up.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

open Helmholtz.Concentration.BTwo.Ge

def mask : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, t => f (2*t) - f t
  | n+1, f, t => 2^(n+2) * mask n f t - mask n f (2*t)

def gain : ℕ → ℝ
  | 0 => 1
  | n+1 => (2^(n+2)-2)*gain n

def purePower (j : ℕ) (a : ℝ) (t : ℝ) := t^j * a

theorem gain_lower (n : ℕ) : 1 ≤ gain n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h : (2:ℝ)^2 ≤ 2^(n+2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [gain]
    exact one_le_mul_of_one_le_of_one_le (by linarith) ih

theorem mask_add (n : ℕ) (f g : ℝ → ℝ) (t : ℝ) :
    mask n (fun s ↦ f s + g s) t = mask n f t + mask n g t := by
  induction n generalizing t with
  | zero => simp only [mask]; ring
  | succ n ih => simp only [mask,ih]; ring

theorem mask_sub (n : ℕ) (f g : ℝ → ℝ) (t : ℝ) :
    mask n (fun s ↦ f s - g s) t = mask n f t - mask n g t := by
  induction n generalizing t with
  | zero => simp only [mask]; ring
  | succ n ih => simp only [mask,ih]; ring

theorem mask_scale (n j : ℕ) (a t : ℝ) :
    mask n (purePower j a) (2*t) = 2^j * mask n (purePower j a) t := by
  induction n generalizing t with
  | zero => simp only [mask,purePower,mul_pow]; ring
  | succ n ih =>
    simp only [mask, ih (2*t), ih t]
    ring

theorem mask_polynomial (n j : ℕ) (a t : ℝ) (h : j ≤ n+1) :
    mask n (purePower j a) t = if j = 1 then gain n*t*a else 0 := by
  induction n generalizing j t with
  | zero =>
    interval_cases j <;> norm_num [mask,gain,purePower] <;> ring
  | succ n ih =>
    rw [mask,mask_scale]
    rcases eq_or_lt_of_le h with he|he
    · subst j
      rw [if_neg (by omega : n+1+1 ≠ 1)]
      ring
    · rw [ih j t (by omega),gain]
      split
      · rename_i hj
        subst j
        ring
      · ring

theorem mask_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    mask n (fun u ↦ ∑ i ∈ s, F i u) t = ∑ i ∈ s, mask n (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [sub_self] using mask_sub n (fun _ ↦ 0) (fun _ ↦ 0) t
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [mask_add,ih]

theorem mask_taylor (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    mask n (polyAt f (n+1)) t = gain n*t*deriv f 0 := by
  let F (j : ℕ) := purePower j (rc f 0 j)
  change mask n (fun u ↦ ∑ i ∈ Finset.range (n+1+1),F i u) t = _
  rw [mask_sum,Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega : 1 < n+1+1))]
  · unfold F
    rw [mask_polynomial _ _ _ _ (by omega)]
    simp [rc,iteratedDeriv_one]
  · intro j hj hj₁
    have h := Finset.mem_range.mp hj
    unfold F
    rw [mask_polynomial _ _ _ _ (by omega),if_neg hj₁]

#print axioms gain_lower
#print axioms mask_add
#print axioms mask_sub
#print axioms mask_scale
#print axioms mask_polynomial
#print axioms mask_sum
#print axioms mask_taylor
end Helmholtz.Simple.PhaseLift.Single
end
