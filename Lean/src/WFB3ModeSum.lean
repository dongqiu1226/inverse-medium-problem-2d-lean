import Helmholtz.SimpleExamples

/-!
Lemma 5.8, lines 2054–2060. A signed pair of Fourier modes contributes
to a shell of total degree |j|+|l|. Rotation cancels the low shells
and a factorial convolution controls the remainder. Convergence of
the partial sums is required only in the actual measurement space.
-/
noncomputable section
namespace Helmholtz.Simple.ModeEstimate
open Helmholtz.Data Filter
open scoped Topology
set_option maxHeartbeats 1200000

abbrev Modes := ℕ → ℕ → Bool → Bool → Pattern

def signedIndex (i : ℕ) (s : Bool) : ℤ := if s then (i:ℤ) else -(i:ℤ)

def shell (c : Modes) (p : ℕ) : Pattern :=
  ∑ i ∈ Finset.range (p+1), ∑ s : Bool, ∑ t : Bool, c i (p-i) s t

def covariance (N : ℕ) (c : Modes) : Prop :=
  ∀ i j s t,
    Complex.exp ((((signedIndex i s + signedIndex j t : ℤ) : ℝ) *
      Real.pi / (N:ℝ) : ℝ) * Complex.I) • c i j s t = -c i j s t

def factorialBound (A K : ℝ) (c : Modes) : Prop :=
  ∀ i j s t, ‖c i j s t‖ ≤ A * ((K/8)^(i+j) / ((i.factorial:ℝ)*j.factorial))

def expansion (N : ℕ) (A K : ℝ) (f : Pattern) : Prop :=
  ∃ c : Modes, covariance N c ∧ factorialBound A K c ∧
    Tendsto (fun L : ℕ => ∑ p ∈ Finset.range L, shell c p) atTop (𝓝 f)

variable {N p i : ℕ} {A K : ℝ} {c : Modes}

theorem signed_abs (i : ℕ) (s : Bool) : |signedIndex i s| = (i:ℤ) := by
  cases s <;> simp [signedIndex]

theorem low_shell (hN : 0 < N) (h : covariance N c) (hp : p < N) : shell c p = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  replace hi := Finset.mem_range.mp hi
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro t _
  by_contra hn
  have he : Complex.exp ((((signedIndex i s + signedIndex (p-i) t : ℤ) : ℝ) *
      Real.pi / (N:ℝ) : ℝ) * Complex.I) = -1 := by
    apply smul_left_injective ℂ hn
    dsimp only
    rw [h i (p-i) s t,neg_one_smul]
  have hg := angular_gap (rotation_selection (j := signedIndex i s) (l := signedIndex (p-i) t)
    hN (one_ne_zero : (1:ℂ) ≠ 0) (by rw [he,mul_one]))
  rw [signed_abs,signed_abs] at hg
  omega

theorem factorial_block (hi : i ≤ p) (K : ℝ) :
    (K/8)^(i+(p-i)) / ((i.factorial:ℝ)*(p-i).factorial) =
      (p.choose i:ℝ) * ((K/8)^p / (p.factorial:ℝ)) := by
  have h : (p.choose i:ℝ) * (i.factorial:ℝ) * ((p-i).factorial:ℝ) = (p.factorial:ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  rw [Nat.add_sub_of_le hi,← mul_div_assoc]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linear_combination (-(K/8)^p)*h

theorem shell_bound (h : factorialBound A K c) (p : ℕ) :
    ‖shell c p‖ ≤ 4*A * ((K/4)^p / (p.factorial:ℝ)) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (p+1),
          4 * (A * ((p.choose i:ℝ) * ((K/8)^p / (p.factorial:ℝ)))) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [← factorial_block hi' K]
      apply (norm_sum_le _ _).trans
      refine (Finset.sum_le_sum (fun s _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum (fun t _ => h i (p-i) s t)))).trans_eq ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
      ring
    _ = _ := by
      rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,
        ← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
      rw [show K/4 = 2*(K/8) by ring,mul_pow]
      ring

theorem sum_bound (hN : 0 < N) (h : covariance N c) (hf : factorialBound A K c)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (L : ℕ) :
    ‖∑ p ∈ Finset.range L, shell c p‖ ≤ 4*A * poissonTail (K/4) N := by
  have hl : ∑ p ∈ Finset.range N, ‖shell c p‖ = 0 := by
    refine Finset.sum_eq_zero (fun p hp => ?_)
    rw [low_shell hN h (Finset.mem_range.mp hp),norm_zero]
  have hs : Summable (fun p : ℕ => (K/4)^(p+N) / ((p+N).factorial:ℝ)) :=
    (summable_nat_add_iff N).mpr (Real.summable_pow_div_factorial _)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_add_left L N)) (fun _ _ _ => norm_nonneg _)).trans
  rw [Finset.sum_range_add,hl,zero_add]
  have hb (i : ℕ) : ‖shell c (N+i)‖ ≤ 4*A * ((K/4)^(i+N) / ((i+N).factorial:ℝ)) := by
    rw [Nat.add_comm N i]
    exact shell_bound hf _
  apply (Finset.sum_le_sum (fun i _ => hb i)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)

theorem expansion_bound (hN : 0 < N) (hA : 0 ≤ A) (hK : 0 ≤ K)
    {f : Pattern} (he : expansion N A K f) :
    ‖f‖ ≤ 4*A * poissonTail (K/4) N := by
  obtain ⟨c,h,hf,ht⟩ := he
  exact le_of_tendsto ht.norm (Eventually.of_forall (sum_bound hN h hf hA hK))

#print axioms signed_abs
#print axioms low_shell
#print axioms factorial_block
#print axioms shell_bound
#print axioms sum_bound
#print axioms expansion_bound
end Helmholtz.Simple.ModeEstimate
end
