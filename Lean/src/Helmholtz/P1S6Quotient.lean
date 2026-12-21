import Helmholtz.P1S6OneSided

/-! Lemma 6.3, lines 2513–2555. Class C. Step quotients stay inside any norm ball containing all corresponding derivatives on the step segment. Covers vector-valued functions without a scalar mean-value identity. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Difference

variable {t b C : ℝ} {m : ℕ} {f : ℕ → ℝ → F} {c : F}

theorem quotient (ht : t ≠ 0)
    (hd : ∀ i < m, ∀ s : ℝ, 0 ≤ s → s ≤ m →
      HasDerivAt (f i) (f (i+1) (b+s*t)) (b+s*t))
    (he : ∀ s : ℝ, 0 ≤ s → s ≤ m → ‖f m (b+s*t) - c‖ ≤ C) :
    ‖step t m (f 0) b - c‖ ≤ C := by
  induction m generalizing f b with
  | zero => simpa [step] using he 0 le_rfl (by simp)
  | succ m ih =>
    rw [step]
    refine secant (g:=step t m (f 1)) ht ?_ ?_
    · intro s hs
      apply propagate
      intro u hu hu'
      rw [show b+s*t+u*t=b+(s+u)*t by ring]
      exact hd 0 (Nat.succ_pos m) _ (add_nonneg hs.1 hu) (by push_cast;linarith [hs.2])
    intro s hs
    apply ih (f:=fun i => f (i+1))
    · intro i hi u hu hu'
      rw [show b+s*t+u*t=b+(s+u)*t by ring]
      exact hd _ (Nat.succ_lt_succ hi) _ (add_nonneg hs.1 hu) (by push_cast;linarith [hs.2])
    intro u hu hu'
    rw [show b+s*t+u*t=b+(s+u)*t by ring]
    exact he _ (add_nonneg hs.1 hu) (by push_cast;linarith [hs.2])

theorem estimate (ht : t ≠ 0)
    (hd : ∀ i < m, ∀ s : ℝ, 0 ≤ s → s ≤ m →
      HasDerivAt (f i) (f (i+1) (b+s*t)) (b+s*t))
    (he : ∀ s : ℝ, 0 ≤ s → s ≤ m → ‖f m (b+s*t)‖ ≤ C) :
    ‖step t m (f 0) b‖ ≤ C := by
  simpa only [sub_zero] using quotient (c:=0) ht hd (by simpa only [sub_zero] using he)

theorem accuracy (ht : t ≠ 0) (hC : 0 ≤ C)
    (hd : ∀ i < m+1, ∀ s : ℝ, 0 ≤ s → s ≤ m →
      HasDerivAt (f i) (f (i+1) (b+s*t)) (b+s*t))
    (he : ∀ s : ℝ, 0 ≤ s → s ≤ m → ‖f (m+1) (b+s*t)‖ ≤ C) :
    ‖step t m (f 0) b - f m b‖ ≤ C*m*|t| := by
  apply quotient ht (fun i hi => hd i (by omega))
  intro s hs hs'
  have hh (u : ℝ) (hu : u ∈ Icc 0 s) :
      HasDerivAt (fun v => f m (b+v*t)) (t • f (m+1) (b+u*t)) u := by
    have hi : HasDerivAt (fun v => b+v*t) t u := by
      simpa using ((hasDerivAt_id' u).mul_const t).const_add b
    exact (hd m (Nat.lt_succ_self _) u hu.1 (hu.2.trans hs')).scomp u hi
  have hp (u : ℝ) (hu : u ∈ Icc 0 s) : ‖t • f (m+1) (b+u*t)‖ ≤ |t| * C := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (he _ hu.1 (hu.2.trans hs')) (abs_nonneg _)
  have hg := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hh u hu).hasDerivWithinAt) hp (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  simp only [zero_mul,add_zero,sub_zero,Real.norm_of_nonneg hs] at hg
  exact (hg.trans (mul_le_mul_of_nonneg_left hs' (mul_nonneg (abs_nonneg _) hC))).trans_eq
    (by ring)


#print axioms quotient
#print axioms estimate
#print axioms accuracy
end Difference
end Helmholtz.Instability.P1Flow

