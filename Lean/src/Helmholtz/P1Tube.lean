import Mathlib

/-!
Lemma 4.2, lines 856–891. Category C. The transport step uses the
differential inequality (tube), with the cutoffs numbered from the
largest one inwards. We isolate the proof from that inequality onward.
No assumptions of arbitrary-order smallness of the final operator.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Helmholtz.P1Tube

/-- Uniform constants for the nested moving cutoffs. -/
def cost (C T : ℝ) : ℕ → ℝ
  | 0 => C
  | k+1 => C + (C * cost C T k + C) * T

theorem cost_pos {C T : ℝ} (hc : 0 < C) (ht : 0 ≤ T) (k : ℕ) :
    0 < cost C T k := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [cost]
    positivity

/-- The first cutoff is the largest. The residual bounds are required
only to order q^N, where q = h^(1-ρ). None of the intermediate energy
derivatives are assumed nonnegative. -/
theorem tube_bound {N : ℕ} {C T q : ℝ} (hc : 0 < C) (ht : 0 ≤ T)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (E : ℕ → ℝ → ℝ)
    (horigin : ∀ i < N, E (i+1) 0 ≤ C * q^N)
    (houter : ∀ t ∈ Icc 0 T, E 0 t ≤ C)
    (hcont : ∀ i < N, ContinuousOn (E (i+1)) (Icc 0 T))
    (hdiff : ∀ i < N, DifferentiableOn ℝ (E (i+1)) (Ioo 0 T))
    (hder : ∀ i < N, ∀ t ∈ Ioo 0 T,
      deriv (E (i+1)) t ≤ C * q * E i t + C * q^N) :
    ∀ i ≤ N, ∀ t ∈ Icc 0 T, E i t ≤ cost C T i * q^i := by
  intro i
  induction i with
  | zero =>
    intro _ t ht'
    simpa [cost] using houter t ht'
  | succ i ih =>
    intro hi t ht'
    have hl : i < N := hi
    have hp := cost_pos hc ht i
    have hsmall := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq hq1 hi) hc.le
    let B := (C * cost C T i + C) * q^(i+1)
    have hB : 0 ≤ B := by unfold B; positivity
    have hder' : ∀ s ∈ Ioo 0 T, deriv (E (i+1)) s ≤ B := by
      intro s hs
      apply (hder i hl s hs).trans
      apply (add_le_add (mul_le_mul_of_nonneg_left
        (ih hl.le s (Ioo_subset_Icc_self hs)) (mul_nonneg hc.le hq)) hsmall).trans
      unfold B
      rw [pow_succ]
      exact le_of_eq (by ring)
    have hmv := (convex_Icc (0:ℝ) T).image_sub_le_mul_sub_of_deriv_le
      (hcont i hl) (by rw [interior_Icc]; exact hdiff i hl)
      (C := B) (by rw [interior_Icc]; exact hder') 0 (left_mem_Icc.mpr ht) t ht' ht'.1
    rw [sub_zero] at hmv
    have h := hmv.trans (mul_le_mul_of_nonneg_left ht'.2 hB)
    have h0 := (horigin i hl).trans hsmall
    rw [cost]
    unfold B at h
    linarith only [h,h0]

/-- Choice of order after fixing the geometric mesh, including the
square root loss converting an energy into a norm. -/
theorem tube_norm {N : ℕ} {C T h ρ M : ℝ} (hc : 0 < C) (ht : 0 ≤ T)
    (hh : 0 < h) (hh1 : h ≤ 1) (hr : ρ < 1)
    (horder : 2*M ≤ (1-ρ) * (N:ℝ))
    (E : ℕ → ℝ → ℝ)
    (horigin : ∀ i < N, E (i+1) 0 ≤ C * (h ^ (1-ρ))^N)
    (houter : ∀ t ∈ Icc 0 T, E 0 t ≤ C)
    (hcont : ∀ i < N, ContinuousOn (E (i+1)) (Icc 0 T))
    (hdiff : ∀ i < N, DifferentiableOn ℝ (E (i+1)) (Ioo 0 T))
    (hder : ∀ i < N, ∀ t ∈ Ioo 0 T,
      deriv (E (i+1)) t ≤ C * h ^ (1-ρ) * E i t + C * (h ^ (1-ρ))^N)
    {A : ℝ} (hend : A^2 ≤ E N T) :
    A ≤ Real.sqrt (cost C T N) * h^M := by
  have hq : h ^ (1-ρ) ≤ 1 := Real.rpow_le_one hh.le hh1 (sub_nonneg.mpr hr.le)
  have h := hend.trans (tube_bound hc ht (by positivity) hq E horigin houter hcont hdiff
    hder N le_rfl T (right_mem_Icc.mpr ht))
  have hpos := (cost_pos hc ht N).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hpos, ← Real.rpow_mul_natCast hh.le]
  rw [← Real.rpow_mul_natCast hh.le] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh hh1 (by push_cast; linarith)) hpos)

#print axioms cost_pos
#print axioms tube_bound
#print axioms tube_norm
end Helmholtz.P1Tube
end

