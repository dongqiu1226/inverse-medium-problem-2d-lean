import GeControlledRows

/-!
Appendix B.2, lines 2990–3000. Classification C.
A lower bound of 1/2 controls inversion of an arbitrary scalar factor.
Taking r derivatives of f times its reciprocal isolates precisely
the term f(s) times the unknown top derivative.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def invCost (N : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => 2
  | k+1 => invCost N B k + 2*((N:ℝ)+1)*B*invCost N B k

variable {N r k : ℕ} {A B C s : ℝ} {f g : ℝ → ℝ}

theorem invCost_pos (N : ℕ) (hB : 0 ≤ B) (k : ℕ) : 0 < invCost N B k := by
  induction k with
  | zero => simp [invCost]
  | succ k ih => rw [invCost]; positivity

theorem invCost_mono (N : ℕ) (hB : 0 ≤ B) (k : ℕ) :
    invCost N B k ≤ invCost N B (k+1) := by
  have h := invCost_pos N hB k
  rw [invCost]
  exact le_add_of_nonneg_right (by positivity)

theorem reciprocal_step (hf : Cap N A s (k+1) B f) (hg : Cap N A s k C g)
    (hc : NearC (k+1) g s) (ht : (fun u ↦ f u * g u) =ᶠ[𝓝 s] (fun _ ↦ 1))
    (hl : 1/2 ≤ f s) (ha : 1 ≤ A) (hk : k+1 ≤ N) :
    |rc g s (k+1)| ≤ 2*((N:ℝ)+1)*B*C * weight N A (k+1) := by
  let R (j : ℕ) := rc f s (j+1) * rc g s (k-j)
  have he := rc_congr ht (k+1)
  rw [hf.1.rc_mul hc le_rfl,rc_const,if_neg (Nat.succ_ne_zero _),
    Finset.sum_range_succ',rc_zero,Nat.sub_zero] at he
  have he' : (∑ j ∈ Finset.range (k+1), R j) + f s * rc g s (k+1) = 0 := by
    simpa only [R,Nat.succ_sub_succ_eq_sub] using he
  have heq : |f s| * |rc g s (k+1)| = |∑ j ∈ Finset.range (k+1), R j| := by
    rw [← abs_mul,show f s * rc g s (k+1) = -(∑ j ∈ Finset.range (k+1), R j) by
      linarith,abs_neg]
  have h₀ := weight_pos ha N (k+1)
  have h₁ := hf.2.1
  have h₂ := hg.2.1
  have hR (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      |R j| ≤ B*C * weight N A (k+1) := by
    have hj' := Finset.mem_range.mp hj
    have hu := hf.2.2 (j+1) (by omega)
    have hv := hg.2.2 (k-j) (by omega)
    unfold R
    rw [abs_mul]
    refine (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)).trans ?_
    rw [mul_mul_mul_comm]
    have ht' : j+1+(k-j) = k+1 := by omega
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg h₁ h₂)
    exact (weight_pair ha (by omega) (ht'.trans_le hk)).trans_eq (congrArg _ ht')
  calc
    _ ≤ 2*(|f s| * |rc g s (k+1)|) := by
      nlinarith [mul_le_mul_of_nonneg_right (hl.trans (le_abs_self _)) (abs_nonneg (rc g s (k+1)))]
    _ = 2*|∑ j ∈ Finset.range (k+1), R j| := by rw [heq]
    _ ≤ 2*(∑ _j ∈ Finset.range (k+1), B*C*weight N A (k+1)) :=
      mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hR)) (by norm_num)
    _ = 2*(((k:ℝ)+1)*(B*C*weight N A (k+1))) := by simp
    _ ≤ 2*(((N:ℝ)+1)*(B*C*weight N A (k+1))) := by
      have hkn : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
      gcongr
    _ = _ := by ring

theorem Cap.inv (hf : Cap N A s r B f) (hl : 1/2 ≤ f s) (ha : 1 ≤ A) (hr : r ≤ N) :
    Cap N A s r (invCost N B r) (fun u ↦ (f u)⁻¹) := by
  have hp : 0 < f s := lt_of_lt_of_le (by norm_num) hl
  have he : ∀ᶠ u in 𝓝 s, f u ≠ 0 :=
    hf.1.at_point.continuousAt.eventually_ne hp.ne'
  have hc : NearC r (fun u ↦ (f u)⁻¹) s := by
    filter_upwards [hf.1,he] with u hu hv
    exact hu.inv hv
  refine ⟨hc,(invCost_pos N hf.2.1 r).le,?_⟩
  induction r with
  | zero =>
    intro j hj
    have he' : j = 0 := by omega
    rw [he',rc_zero,abs_of_pos (inv_pos.mpr hp),invCost]
    exact ((inv_le_iff_one_le_mul₀ hp).mpr (by linarith)).trans
      (le_mul_of_one_le_right (by norm_num) (weight_one ha _ _))
  | succ k ih =>
    have hf₀ := hf.resize ha (Nat.le_succ k) le_rfl
    have hc₀ := hc.mono (Nat.le_succ k)
    have hg : Cap N A s k (invCost N B k) (fun u ↦ (f u)⁻¹) :=
      ⟨hc₀,(invCost_pos N hf.2.1 k).le,ih hf₀ (by omega) hc₀⟩
    intro i hi
    rcases eq_or_lt_of_le hi with hei|hei
    · subst i
      have ht := he.mono (fun u hu ↦ mul_inv_cancel₀ hu)
      have h := reciprocal_step hf hg hc ht hl ha hr
      exact h.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (invCost_pos N hf.2.1 k).le) (weight_pos ha _ _).le)
    · exact (hg.resize ha le_rfl (invCost_mono N hf.2.1 k)).2.2 _ (by omega)

#print axioms invCost_pos
#print axioms invCost_mono
#print axioms reciprocal_step
#print axioms Cap.inv
end Helmholtz.Concentration.BTwo.Ge
end
