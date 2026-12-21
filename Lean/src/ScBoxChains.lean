import ScSeparatedPair

/-!
Lemma 4.2, lines 847–853 and 884–889. Finite insertion and
elimination of all paths. Each spectral insertion is tested
against the original full evolution from the input. No pairwise
estimate is applied to a sum without separating its factors.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {ι : Type*} [Fintype ι]

def reaches (start : ι → Prop) (edge : ι → ι → Prop) : ℕ → ι → Prop
  | 0, i => start i
  | n+1, i => ∃ j, reaches start edge n j ∧ edge j i

def boxes (R : ι → Op) : Op := ∑ i, R i

def cutPrefix (D Y : Op) (R : ι → Op) : ℕ → Op
  | 0 => Y
  | n+1 => D.comp ((boxes R).comp (cutPrefix D Y R n))

def growth (ι : Type*) [Fintype ι] (K : ℝ) := 1 + (Fintype.card ι:ℝ) * K

variable {D Y B : Op} {R : ι → Op} {n : ℕ} {K η : ℝ}

theorem growth_one (ι : Type*) [Fintype ι] (hk : 1 ≤ K) : 1 ≤ growth ι K :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith))

theorem comp_bound {A B : Op} {K H : ℝ} (ha : ‖A‖ ≤ K) (hb : ‖B‖ ≤ H) :
    ‖A.comp B‖ ≤ K*H :=
  (A.opNorm_comp_le B).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem comp_contraction (hd : ‖D‖ ≤ 1) (L : Op) : ‖D.comp L‖ ≤ ‖L‖ :=
  (comp_bound hd le_rfl).trans_eq (one_mul _)

theorem box_sum {A : Op} (ha : ∀ i, ‖A.comp (R i)‖ ≤ K) :
    ‖A.comp (boxes R)‖ ≤ Fintype.card ι * K := by
  have he : A.comp (boxes R) = ∑ i, A.comp (R i) := by
    ext x : 1
    simp [boxes,ContinuousLinearMap.sum_apply]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)

theorem boxes_bound (hr : ∀ i, ‖R i‖ ≤ K) :
    ‖boxes R‖ ≤ Fintype.card ι * K := by
  unfold boxes
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)

theorem box_expand (A : Op) (R : ι → Op) (Z : Op) :
    A.comp ((boxes R).comp Z) = ∑ j, A.comp ((R j).comp Z) := by
  ext x : 1
  simp [boxes,ContinuousLinearMap.sum_apply]

theorem cutPrefix_bound (hk : 1 ≤ K) (hd : ‖D‖ ≤ 1) (hy : ‖Y‖ ≤ K)
    (hr : ∀ i, ‖R i‖ ≤ K) (n : ℕ) :
    ‖cutPrefix D Y R n‖ ≤ K * growth ι K ^ n := by
  have hp : 0 < K := by linarith
  induction n with
  | zero => simpa [cutPrefix] using hy
  | succ n ih =>
    rw [cutPrefix]
    refine (comp_contraction hd _).trans ((comp_bound (boxes_bound hr) ih).trans ?_)
    rw [pow_succ]
    have h : 0 ≤ K*growth ι K ^ n :=
      mul_nonneg hp.le (pow_nonneg (zero_le_one.trans (growth_one ι hk)) _)
    unfold growth at *
    linarith

/-- The order of insertion matters: the hlocal hypothesis
is always evaluated on E j, never on the sum of the previous
localized paths. -/
theorem insertion_error (hk : 1 ≤ K) (he : 0 ≤ η)
    (hd : ‖D‖ ≤ 1) (hr : ∀ i, ‖R i‖ ≤ K)
    (E : ℕ → Op) (hzero : E 0 = Y) (hstep : ∀ j < n, E (j+1) = D.comp (E j))
    (hlocal : ∀ j ≤ n, ‖E j - (boxes R).comp (E j)‖ ≤ η) :
    ∀ j ≤ n, ‖E j - (boxes R).comp (cutPrefix D Y R j)‖ ≤ growth ι K ^ j * η := by
  have hp : 0 < K := by linarith
  intro j
  induction j with
  | zero =>
    intro _
    simpa [cutPrefix,hzero] using hlocal 0 (Nat.zero_le _)
  | succ j ih =>
    intro hj
    let Z := (boxes R).comp (cutPrefix D Y R j)
    have heq : E (j+1) - (boxes R).comp (cutPrefix D Y R (j+1)) =
        (E (j+1) - (boxes R).comp (E (j+1))) +
        (boxes R).comp (D.comp (E j - Z)) := by
      ext x : 1
      simp only [Z,cutPrefix,hstep j hj,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,map_sub]
      abel
    rw [heq]
    have ht := (comp_contraction hd (E j-Z)).trans (ih (Nat.le_of_succ_le hj))
    refine (norm_add_le _ _).trans
      ((add_le_add (hlocal _ hj) (comp_bound (boxes_bound hr) ht)).trans ?_)
    have hx := mul_le_mul_of_nonneg_right (one_le_pow₀ (growth_one ι hk) (n := j)) he
    rw [pow_succ]
    unfold growth at *
    linarith


variable {start stop : ι → Prop} {edge : ι → ι → Prop}

/-- All the mass at an unreachable box is small. If the last
edge is forbidden, keep the complete previous prefix on its
right. Otherwise use the induction hypothesis at that box. -/
theorem unreachable_bound (hk : 1 ≤ K) (he : 0 ≤ η)
    (hd : ‖D‖ ≤ 1) (hy : ‖Y‖ ≤ K) (hr : ∀ i, ‖R i‖ ≤ K)
    (hstart : ∀ i, ¬start i → ‖(R i).comp Y‖ ≤ η)
    (hedge : ∀ i j, ¬edge i j → ‖(R j).comp (D.comp (R i))‖ ≤ η)
    (n : ℕ) (i : ι) (hn : ¬reaches start edge n i) :
    ‖(R i).comp (cutPrefix D Y R n)‖ ≤ K*growth ι K ^ n * η := by
  have hp : 0 < K := by linarith
  have hG := zero_le_one.trans (growth_one ι hk)
  induction n generalizing i with
  | zero =>
    simpa only [cutPrefix,pow_zero,mul_one] using
      (hstart i hn).trans (le_mul_of_one_le_left he hk)
  | succ n ih =>
    let Z := cutPrefix D Y R n
    let L := (R i).comp D
    let H := K * growth ι K ^ n * η
    have hH : 0 ≤ H := by unfold H; positivity
    have hbranch (j : ι) : ‖L.comp ((R j).comp Z)‖ ≤ K*H := by
      by_cases h : edge j i
      · have hno : ¬reaches start edge n j := fun hj => hn ⟨j,hj,h⟩
        have hx := (comp_contraction hd ((R j).comp Z)).trans (ih j hno)
        exact comp_bound (A := R i) (B := D.comp ((R j).comp Z)) (hr i) hx
      · have hx := comp_bound (hedge j i h) (cutPrefix_bound hk hd hy hr n)
        refine (show ‖L.comp ((R j).comp Z)‖ ≤ H from
          hx.trans_eq (by unfold H; ring)).trans (le_mul_of_one_le_left hH hk)
    change ‖L.comp ((boxes R).comp Z)‖ ≤ _
    rw [box_expand,pow_succ]
    refine (norm_sum_le _ _).trans ?_
    have hu : ∑ j, ‖L.comp ((R j).comp Z)‖ ≤ Fintype.card ι * (K*H) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hbranch j)
    refine hu.trans ?_
    calc
      _ = ((Fintype.card ι:ℝ)*K) * H := by ring
      _ ≤ growth ι K * H := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hH
      _ = _ := by unfold H; ring

theorem terminal_bound (hk : 1 ≤ K) (he : 0 ≤ η)
    (hd : ‖D‖ ≤ 1) (hy : ‖Y‖ ≤ K) (hr : ∀ i, ‖R i‖ ≤ K) (hb : ‖B‖ ≤ K)
    (hstart : ∀ i, ¬start i → ‖(R i).comp Y‖ ≤ η)
    (hedge : ∀ i j, ¬edge i j → ‖(R j).comp (D.comp (R i))‖ ≤ η)
    (hstop : ∀ i, ¬stop i → ‖B.comp (R i)‖ ≤ η)
    (hn : ∀ i, reaches start edge n i → ¬stop i) :
    ‖B.comp ((boxes R).comp (cutPrefix D Y R n))‖ ≤
      Fintype.card ι * (K*(K*growth ι K ^ n * η)) := by
  let Z := cutPrefix D Y R n
  have hG := zero_le_one.trans (growth_one ι hk)
  have hp : 0 < K := by linarith
  have hbranch (j : ι) : ‖B.comp ((R j).comp Z)‖ ≤ K*(K*growth ι K ^ n * η) := by
    by_cases h : reaches start edge n j
    · have hu := comp_bound (hstop j (hn j h)) (cutPrefix_bound hk hd hy hr n)
      exact (hu.trans_eq (mul_comm _ _)).trans (le_mul_of_one_le_left (by positivity) hk)
    · exact comp_bound hb (unreachable_bound hk he hd hy hr hstart hedge n j h)
  rw [box_expand]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hbranch j)


theorem no_chain (hk : 1 ≤ K) (he : 0 ≤ η)
    (hd : ‖D‖ ≤ 1) (hy : ‖Y‖ ≤ K) (hr : ∀ i, ‖R i‖ ≤ K) (hb : ‖B‖ ≤ K)
    (hstart : ∀ i, ¬start i → ‖(R i).comp Y‖ ≤ η)
    (hedge : ∀ i j, ¬edge i j → ‖(R j).comp (D.comp (R i))‖ ≤ η)
    (hstop : ∀ i, ¬stop i → ‖B.comp (R i)‖ ≤ η)
    (hn : ∀ i, reaches start edge n i → ¬stop i)
    (E : ℕ → Op) (hzero : E 0 = Y) (hstep : ∀ j < n, E (j+1) = D.comp (E j))
    (hlocal : ∀ j ≤ n, ‖E j - (boxes R).comp (E j)‖ ≤ η) :
    ‖B.comp (E n)‖ ≤ K * growth ι K ^ (n+1) * η := by
  let Z := (boxes R).comp (cutPrefix D Y R n)
  have hm := insertion_error hk he hd hr E hzero hstep hlocal n le_rfl
  have ht := terminal_bound hk he hd hy hr hb hstart hedge hstop hn
  have hsplit : B.comp (E n) = B.comp (E n - Z) + B.comp Z := by
    ext x : 1
    simp [ContinuousLinearMap.comp_apply]
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (comp_bound hb hm) ht).trans_eq ?_)
  rw [pow_succ]
  unfold growth
  ring

#print axioms growth_one
#print axioms comp_bound
#print axioms comp_contraction
#print axioms box_sum
#print axioms boxes_bound
#print axioms box_expand
#print axioms cutPrefix_bound
#print axioms insertion_error
#print axioms unreachable_bound
#print axioms terminal_bound
#print axioms no_chain

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
