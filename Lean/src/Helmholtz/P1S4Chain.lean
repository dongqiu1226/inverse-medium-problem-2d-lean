import Mathlib

/-! Lemma 4.2, lines 846–857 and 884–891, C. Finite elimination of
non-reachable boxes in an operator ring. At every insertion the defect
is tested on the full evolution from the input. No estimate is assumed
for a truncated product of transitions. -/
noncomputable section
namespace Helmholtz.P1S4Chain

def cost (A : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => cost A n k + A + n * (A + A * cost A n k)

theorem cost_nonneg {A : ℝ} (ha : 0 ≤ A) (n k : ℕ) : 0 ≤ cost A n k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih => rw [cost]; positivity

theorem cost_mono {A : ℝ} (ha : 0 ≤ A) (n : ℕ) : Monotone (cost A n) := by
  apply monotone_nat_of_le_succ
  intro k
  have hk := cost_nonneg ha n k
  rw [cost]
  exact (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right (by positivity))

variable {ι R : Type*} [Fintype ι] [NormedRing R]

theorem insert (D F : R) (P : ι → R) {A E : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E)
    (k : ℕ) (hd : ‖D‖ ≤ A) (hf : ‖F‖ ≤ A)
    (hpart : ‖F - ∑ i, P i * F‖ ≤ E)
    (hbad : ∀ i, ‖D * P i‖ ≤ E ∨ ‖P i * F‖ ≤ cost A (Fintype.card ι) k * E) :
    ‖D * F‖ ≤ cost A (Fintype.card ι) (k+1) * E := by
  let n := Fintype.card ι
  let c := cost A n k
  have hc : 0 ≤ c := cost_nonneg ha n k
  have hterm (i : ι) : ‖D * (P i * F)‖ ≤ (A + A*c)*E := by
    rcases hbad i with h|h
    · rw [← mul_assoc]
      refine ((norm_mul_le _ _).trans (mul_le_mul h hf (norm_nonneg _) he)).trans ?_
      rw [mul_comm E]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he
    · refine ((norm_mul_le _ _).trans (mul_le_mul hd h (norm_nonneg _) ha)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) he
  have hsum : ‖∑ i, D * (P i * F)‖ ≤ n * ((A+A*c)*E) := by
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hterm i)).trans_eq
      (by simp [n])
  have hrest : ‖D * (F - ∑ i, P i * F)‖ ≤ A*E :=
    (norm_mul_le _ _).trans (mul_le_mul hd hpart (norm_nonneg _) ha)
  have h := (norm_add_le _ _).trans (add_le_add hrest hsum)
  rw [mul_sub,Finset.mul_sum,sub_add_cancel] at h
  refine h.trans ?_
  rw [cost]
  change A*E + n*((A+A*c)*E) ≤ (c+A+n*(A+A*c))*E
  linarith only [mul_nonneg hc he]

def Reach (start : ι → Prop) (step : ℕ → ι → ι → Prop) : ℕ → ι → Prop
  | 0, i => start i
  | k+1, j => ∃ i, Reach start step k i ∧ step k i j

omit [Fintype ι] in
theorem trace {start : ι → Prop} {step : ℕ → ι → ι → Prop} {k : ℕ} {j : ι}
    (h : Reach start step k j) :
    ∃ u : ℕ → ι, start (u 0) ∧ u k = j ∧ ∀ i < k, step i (u i) (u (i+1)) := by
  induction k generalizing j with
  | zero => exact ⟨fun _ => j,h,rfl,fun _ h' => (Nat.not_lt_zero _ h').elim⟩
  | succ k ih =>
    rw [Reach] at h
    obtain ⟨i,hi,hj⟩ := h
    obtain ⟨u,hu,he,hs⟩ := ih hi
    let w := fun l : ℕ => if l ≤ k then u l else j
    refine ⟨w,by simpa [w] using hu,by simp [w],?_⟩
    intro l hl
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h'|h'
    · simpa only [w,if_pos h'.le,if_pos (Nat.succ_le_of_lt h')] using hs l h'
    · subst l
      simpa [w,he] using hj

theorem eliminate (start goal : ι → Prop) (step : ℕ → ι → ι → Prop)
    (F U : ℕ → R) (P : ι → R) (B : R) {A E : ℝ} {L : ℕ}
    (ha : 0 ≤ A) (he : 0 ≤ E)
    (evolve : ∀ k < L, F (k+1) = U k * F k)
    (hf : ∀ k ≤ L, ‖F k‖ ≤ A) (hb : ‖B‖ ≤ A)
    (hd : ∀ k < L, ∀ j, ‖P j * U k‖ ≤ A)
    (hpart : ∀ k ≤ L, ‖F k - ∑ i, P i * F k‖ ≤ E)
    (hin : ∀ i, ¬ start i → ‖P i * F 0‖ ≤ E)
    (hout : ∀ i, ¬ goal i → ‖B * P i‖ ≤ E)
    (hbad : ∀ k < L, ∀ i j, ¬ step k i j → ‖P j * U k * P i‖ ≤ E)
    (hchain : ∀ u : ℕ → ι, start (u 0) → goal (u L) →
      (∀ i < L, step i (u i) (u (i+1))) → False) :
    ‖B * F L‖ ≤ cost A (Fintype.card ι) (L+1) * E := by
  have hsmall : ∀ k ≤ L, ∀ j, ¬ Reach start step k j →
      ‖P j * F k‖ ≤ cost A (Fintype.card ι) k * E := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      rw [cost,one_mul]
      exact hin j hj
    | succ k ih =>
      intro hk j hj
      rw [evolve k hk,← mul_assoc]
      apply insert _ _ P ha he k (hd k hk j) (hf k (Nat.le_of_succ_le hk))
        (hpart k (Nat.le_of_succ_le hk))
      intro i
      by_cases hs : step k i j
      · refine .inr (ih (Nat.le_of_succ_le hk) i ?_)
        intro hr
        exact hj ⟨i,hr,hs⟩
      · exact .inl (hbad k hk i j hs)
  apply insert B (F L) P ha he L hb (hf L le_rfl) (hpart L le_rfl)
  intro i
  by_cases hg : goal i
  · refine .inr (hsmall L le_rfl i ?_)
    intro hr
    obtain ⟨u,hu,he',hs⟩ := trace hr
    exact hchain u hu (he'.symm ▸ hg) hs
  · exact .inl (hout i hg)

#print axioms cost_nonneg
#print axioms cost_mono
#print axioms insert
#print axioms trace
#print axioms eliminate
end Helmholtz.P1S4Chain
end
