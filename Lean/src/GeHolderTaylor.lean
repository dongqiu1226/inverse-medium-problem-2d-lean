import GeFourFifths
import GeScalarTaylor

/-!
Section 5, lines 1545–1555. Classification A/C.
Finite real Taylor estimate with a Hölder last derivative, including
β = 1. No derivative of order ℓ+1 is required.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

open Helmholtz.Concentration.BTwo.Ge

def lineRemainder (f : ℝ → ℝ) (n : ℕ) (t : ℝ) := f t - polyAt f n t

theorem derivative_order (f : ℝ → ℝ) (n : ℕ) :
    iteratedDeriv n (deriv f) = iteratedDeriv (n+1) f := by
  induction n with
  | zero => simp [iteratedDeriv_one]
  | succ n ih => rw [iteratedDeriv_succ,ih,← iteratedDeriv_succ]

theorem holder_taylor {f : ℝ → ℝ} {n : ℕ} {H β t : ℝ}
    (ht : 0 < t) (hβ : 0 < β) (hH : 0 ≤ H)
    (hc : ∀ s ∈ Icc 0 t, NearC n f s)
    (hh : ∀ s ∈ Icc 0 t,
      |iteratedDeriv n f s - iteratedDeriv n f 0| ≤ H*s^β) :
    |lineRemainder f n t| ≤ H*t^((n:ℝ)+β) := by
  induction n generalizing f t with
  | zero =>
    simpa [lineRemainder,polyAt,rc_zero] using hh t ⟨ht.le,le_rfl⟩
  | succ n ih =>
    let R := lineRemainder f (n+1)
    let V := lineRemainder (deriv f) n
    have hr (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt R (V s) s :=
      ((hc s hs).diff (by omega)).hasDerivAt.sub (polyAt_step f n s)
    have hr₀ : R 0 = 0 := by simp [R,lineRemainder,polyAt_zero]
    obtain ⟨s,hs,he⟩ := anchored_mvt (f := R) (g := V) ht
      (fun u hu ↦ (hr _ hu).continuousAt.continuousWithinAt)
      hr₀ (fun u hu ↦ hr _ (Ioo_subset_Icc_self hu))
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc le_rfl hs.2.le
    have hv : |V s| ≤ H*s^((n:ℝ)+β) := by
      apply ih hs.1 (fun u hu ↦ (hc u (hsub hu)).deriv_at)
      intro u hu
      rw [derivative_order]
      exact hh u (hsub hu)
    have hp : s^((n:ℝ)+β) ≤ t^((n:ℝ)+β) :=
      Real.rpow_le_rpow hs.1.le hs.2.le (by positivity)
    change |R t| ≤ _
    rw [he]
    refine (mul_le_mul_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_left hp hH))
      ht.le).trans_eq ?_
    rw [mul_assoc,Nat.cast_succ,show (n:ℝ)+1+β = (n:ℝ)+β+1 by ring,
      Real.rpow_add ht ((n:ℝ)+β) 1,Real.rpow_one]

#print axioms derivative_order
#print axioms holder_taylor
end Helmholtz.Simple.PhaseLift.Single
end
