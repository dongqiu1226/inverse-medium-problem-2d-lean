import InxFiltration

/-!
Constructive asymptotic summation on N² ≤ k ≤ N^J. The chosen finite
number of summands depends on N alone. All fixed symbol derivatives
through any order are controlled on the same family. No asymptotic
summation axiom is required.
-/
noncomputable section
open Finset

namespace Helmholtz.Instability.OffAxis

def enough (u : ℕ → ℕ) (N m : ℕ) : Prop := ∀ s < m, u s ≤ N

def admissible (u : ℕ → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter (enough u N)

theorem admissible_nonempty (u : ℕ → ℕ) (N : ℕ) :
    (admissible u N).Nonempty := by
  classical
  refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ _),?_⟩⟩
  intro i hi
  omega

def horizon (u : ℕ → ℕ) (N : ℕ) :=
  (admissible u N).max' (admissible_nonempty u N)

theorem horizon_enough (u : ℕ → ℕ) (N : ℕ) : enough u N (horizon u N) := by
  classical
  have h := max'_mem (admissible u N) (admissible_nonempty u N)
  exact (mem_filter.mp h).2

theorem horizon_grows (u : ℕ → ℕ) (m : ℕ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → m ≤ horizon u N := by
  classical
  refine ⟨max m ((range m).sup u),?_⟩
  intro N hN
  refine le_max' (admissible u N) m ?_
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  intro i hi
  exact (le_sup (f := u) (mem_range.mpr hi)).trans ((le_max_right _ _).trans hN)

def threshold (C : ℕ → ℕ → ℝ) (M : ℕ → ℕ → ℕ) (s : ℕ) :=
  (range (s+1)).sup (fun t ↦ max (M s t) ⌈C s t * (2:ℝ)^s⌉₊)

theorem threshold_applies (C : ℕ → ℕ → ℝ) (M : ℕ → ℕ → ℕ) {t s N : ℕ}
    (ht : t ≤ s) (hs : s < horizon (threshold C M) N) :
    M s t ≤ N ∧ C s t * (2:ℝ)^s ≤ N := by
  have h : max (M s t) ⌈C s t * (2:ℝ)^s⌉₊ ≤ N :=
    (le_sup (f := fun t ↦ max (M s t) ⌈C s t * (2:ℝ)^s⌉₊)
      (mem_range.mpr (Nat.lt_succ_of_le ht))).trans (horizon_enough _ _ s hs)
  exact ⟨(max_le_iff.mp h).1,(Nat.le_ceil _).trans
    (by exact_mod_cast (max_le_iff.mp h).2)⟩

theorem damped_cost {C k : ℝ} {s n N J : ℕ} (hC : 0 ≤ C)
    (hN : 1 ≤ N) (hk : Band J N k) (hl : n < s) (h : C * (2:ℝ)^s ≤ N) (l : ℕ) :
    C * cost l s N k ≤ ((1/2:ℝ)^s)*cost l n N k := by
  obtain ⟨hn,_,hp⟩ := band_data hN hk
  have hn' := zero_lt_one.trans_le hn
  have hw : C/(N:ℝ) ≤ (1/2:ℝ)^s := by
    rw [div_pow,one_pow]
    exact (div_le_div_iff₀ hn' (by positivity)).mpr (by simpa using h)
  calc
    _ ≤ C * cost l (n+1) N k :=
      mul_le_mul_of_nonneg_left (cost_antitone hN hk l hl) hC
    _ = C/(N:ℝ) * cost l n N k := by rw [cost_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (cost_pos hN hk l n).le

theorem geometric_interval (n m : ℕ) :
    (∑ s ∈ Ico n m, (1/2:ℝ)^s) ≤ 2 := by
  have h : Ico n m ⊆ range m := fun i hi ↦ mem_range.mpr (mem_Ico.mp hi).2
  refine (sum_le_sum_of_subset_of_nonneg h (by intros; positivity)).trans ?_
  have he := geom_sum_mul (1/2:ℝ) m
  linarith [show 0 ≤ (1/2:ℝ)^m by positivity]

variable {S I : Type*} [AddCommGroup S] [Module ℝ S] {p : Jets S I} {J l : ℕ}

def diagonal (u : ℕ → ℕ) (f : ℕ → Family S) : Family S :=
  fun N k ↦ «prefix» f (horizon u N) N k

theorem diagonal_sum {f : ℕ → Family S} (h : ∀ s : ℕ, Grade p J l s (f s)) :
    ∃ B : Family S, ∀ n : ℕ, Grade p J l n (B-«prefix» f n) := by
  classical
  unfold Grade at h
  choose C M hCM using h
  have hC := fun s t ↦ (hCM s t).1
  have hM := fun s t ↦ (hCM s t).2
  let u := threshold C M
  refine ⟨diagonal u f,?_⟩
  intro n t
  let r := max (n+1) t
  have hr : n < r := (Nat.lt_succ_self n).trans_le (le_max_left (n+1) t)
  have ht : t ≤ r := le_max_right _ _
  have he : Grade p J l n («prefix» f r-«prefix» f n) := by
    rw [prefix_diff f hr.le]
    refine grade_finite ?_
    intro j hj
    have hgrade : Grade p J l j (f j) := fun b ↦ ⟨C j b,M j b,hC j b,hM j b⟩
    exact hgrade.weaken (mem_Ico.mp hj).1
  obtain ⟨A,L,hA,hL⟩ := he t
  obtain ⟨K,hK⟩ := horizon_grows u r
  refine ⟨2+A,max K L,by positivity,?_⟩
  intro N hN hn k hk i hi j hj
  let m := horizon u N
  have hrm : r ≤ m := hK N ((le_max_left _ _).trans hN)
  have htail : ‖p.value i j ((«prefix» f m-«prefix» f r) N k)‖ ≤ 2 * cost l n N k := by
    rw [prefix_diff f hrm]
    simp only [Finset.sum_apply,map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (geometric_interval r m)
      (cost_pos hn hk l n).le)
    rw [sum_mul]
    refine sum_le_sum ?_
    intro s hs
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hs
    obtain ⟨hm,hc⟩ := threshold_applies C M (ht.trans h₁) h₂
    exact (hM s t N hm hn k hk i hi j hj).trans
      (damped_cost (hC s t) hn hk (hr.trans_le h₁) hc l)
  have hw : (diagonal u f - «prefix» f n) N k =
      ((«prefix» f m-«prefix» f r) + («prefix» f r-«prefix» f n)) N k := by
    rw [sub_add_sub_cancel]
    rfl
  rw [hw,Pi.add_apply,Pi.add_apply,map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add htail
    (hL N ((le_max_right _ _).trans hN) hn k hk i hi j hj))

#print axioms admissible_nonempty
#print axioms horizon_enough
#print axioms horizon_grows
#print axioms threshold_applies
#print axioms damped_cost
#print axioms geometric_interval
#print axioms diagonal_sum

end Helmholtz.Instability.OffAxis
end
