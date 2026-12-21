import Helmholtz.P1S5Rational
import P1S5Preserve

/-!
Class C. Lemma 5.9, source/main.tex 3131–3142.
The angular character has arbitrary frequency m. Only the order k
of the intercept derivative enters the finite moment budget.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Helmholtz.Concentration MeasureTheory Real
set_option maxHeartbeats 1350000

variable {G : Plane → ℂ} {s v h c : ℝ} {d D k m : ℕ} {f : ℝ → ℂ}

theorem Good.angle_base (hf : Good s D f) (hs : s = 1 ∨ s = -1)
    (hh : 0 < h) (hd : 2 ≤ d) (hk : d+k ≤ D) (hm : m ≤ 1)
    (hp : (k+1)%2=m%2) :
    Good s d (fun x => angleWeight s h k m x*f x) := by
  induction k using Nat.twoStepInduction generalizing d with
  | zero =>
    have he : m = 1 := by omega
    subst m
    simp_rw [angle_zero hs]
    exact ⟨hf.1.factor (hf.2.int (by omega)) hh,
      (hf.weaken (by omega : d ≤ D)).2.factor_mul _ _⟩
  | one =>
    have he : m = 0 := by omega
    subst m
    simp_rw [angle_one,one_mul]
    exact hf.weaken (by omega)
  | more k ih _ =>
    have ht := ih (d:=d+2) (by omega) (by omega) (by omega)
    have hn : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
    simp_rw [angle_order,mul_assoc]
    exact ht.poly hn hd h

theorem Good.angle (hf : Good s D f) (hs : s = 1 ∨ s = -1)
    (hh : 0 < h) (hd : 2 ≤ d) (hk : d+k ≤ D) (hp : (k+1)%2=m%2) :
    Good s d (fun x => angleWeight s h k m x*f x) := by
  induction m using Nat.twoStepInduction with
  | zero => exact hf.angle_base hs hh hd hk (by omega) hp
  | one => exact hf.angle_base hs hh hd hk (by omega) hp
  | more m ih _ =>
    simp_rw [angle_freq hs,mul_assoc]
    exact (ih (by omega)).shift hh hd

theorem weighted_row (hg : ConeDecay G c D) (hc : 0 < c) (he : Exterior c s v)
    (hd : 4 ≤ D) (hk : 2+k ≤ D) (hh : 0 < h) (hp : (k+1)%2=m%2) (y : ℝ) :
    (∫ x, angleWeight s h k m x * row G v k y x) = 0 := by
  have hs : s = 1 ∨ s = -1 := he.imp And.left And.left
  have hf : Good s D (row G v k y) :=
    ⟨orth_row hg hc he hd (by omega) y,row_decay hg (by omega) v y⟩
  exact (hf.angle hs hh le_rfl hk hp).int_zero le_rfl

#print axioms Good.angle_base
#print axioms Good.angle
#print axioms weighted_row
end Helmholtz.P1S5Slice
end
