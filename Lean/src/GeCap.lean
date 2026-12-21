import GeRealSeries

/-!
Appendix B.2, lines 2991–2999. Classification C.
Only the top variation is unknown. The weight assigned to that one
order is arbitrary and at least one. It occurs at most once in each
Leibniz product, even in a differentiated row with the shift by one.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def weight (N : ℕ) (A : ℝ) (i : ℕ) := if i < N then 1 else A

def Cap (N : ℕ) (A s : ℝ) (r : ℕ) (B : ℝ) (f : ℝ → ℝ) : Prop :=
  NearC r f s ∧ 0 ≤ B ∧ ∀ i ≤ r, |rc f s i| ≤ B * weight N A i

variable {N r i j k q : ℕ} {A s B D : ℝ} {f g : ℝ → ℝ}

theorem weight_one (ha : 1 ≤ A) (N i : ℕ) : 1 ≤ weight N A i := by
  unfold weight
  split <;> linarith

theorem weight_pos (ha : 1 ≤ A) (N i : ℕ) : 0 < weight N A i :=
  zero_lt_one.trans_le (weight_one ha _ _)

theorem weight_mono (ha : 1 ≤ A) (h : i ≤ j) (N : ℕ) :
    weight N A i ≤ weight N A j := by
  unfold weight
  split_ifs <;> first | exact le_rfl | exact ha | omega

theorem weight_pair (ha : 1 ≤ A) (hn : 0 < N) (h : i+j ≤ N) :
    weight N A i * weight N A j ≤ weight N A (i+j) := by
  by_cases hi : i < N
  · rw [show weight N A i = 1 from if_pos hi,one_mul]
    exact weight_mono ha (by omega) _
  · rw [show weight N A j = 1 from if_pos (by omega),mul_one]
    exact weight_mono ha (by omega) _

theorem rc_product_bound (ha : 1 ≤ A) (hn : 0 < N) (hk : k+q ≤ N)
    (hf : NearC r f s) (hg : NearC r g s) (hr : k ≤ r)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ i ≤ k, |rc f s i| ≤ B * weight N A i)
    (hd : ∀ i ≤ k, |rc g s i| ≤ D * weight N A (i+q)) :
    |rc (fun u ↦ f u * g u) s k| ≤ ((N:ℝ)+1)*B*D * weight N A (k+q) := by
  rw [hf.rc_mul hg hr]
  have hm : 0 ≤ B*D*weight N A (k+q) :=
    mul_nonneg (mul_nonneg hB hD) (weight_pos ha _ _).le
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), |rc f s i * rc g s (k-i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (k+1), B*D*weight N A (k+q) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hi₁ := hb i (by omega)
      have hi₂ := hd (k-i) (by omega)
      have he : i+(k-i+q) = k+q := by omega
      rw [abs_mul]
      refine (mul_le_mul hi₁ hi₂ (abs_nonneg _) ((abs_nonneg _).trans hi₁)).trans ?_
      rw [mul_mul_mul_comm]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hD)
      exact (weight_pair ha hn (he.trans_le hk)).trans_eq (congrArg _ he)
    _ = ((k:ℝ)+1) * (B*D*weight N A (k+q)) := by simp
    _ ≤ ((N:ℝ)+1) * (B*D*weight N A (k+q)) :=
      mul_le_mul_of_nonneg_right
        (by
          have he : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
          linarith) hm
    _ = _ := by ring

theorem Cap.resize (hf : Cap N A s r B f) (ha : 1 ≤ A)
    (hk : k ≤ r) (hB : B ≤ D) : Cap N A s k D f :=
  ⟨hf.1.mono hk,hf.2.1.trans hB,fun i hi ↦
    (hf.2.2 _ (hi.trans hk)).trans
      (mul_le_mul_of_nonneg_right hB (weight_pos ha _ _).le)⟩

theorem Cap.congr (hf : Cap N A s r B f) (he : g =ᶠ[𝓝 s] f) : Cap N A s r B g := by
  refine ⟨hf.1.congr he,hf.2.1,?_⟩
  intro i hi
  rw [rc_congr he]
  exact hf.2.2 i hi

theorem Cap.add (hf : Cap N A s r B f) (hg : Cap N A s r D g) :
    Cap N A s r (B+D) (fun u ↦ f u + g u) := by
  refine ⟨?_,add_nonneg hf.2.1 hg.2.1,?_⟩
  · filter_upwards [hf.1,hg.1] with y hy hz
    exact hy.add hz
  intro i hi
  rw [hf.1.rc_add hg.1 hi,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.2.2 _ hi) (hg.2.2 _ hi))

theorem Cap.mul (hf : Cap N A s r B f) (hg : Cap N A s r D g)
    (ha : 1 ≤ A) (hn : 0 < N) (hr : r ≤ N) :
    Cap N A s r (((N:ℝ)+1)*B*D) (fun u ↦ f u * g u) := by
  refine ⟨?_,mul_nonneg (mul_nonneg (by positivity) hf.2.1) hg.2.1,?_⟩
  · filter_upwards [hf.1,hg.1] with y hy hz
    exact hy.mul hz
  intro i hi
  exact rc_product_bound (q := 0) ha hn (hi.trans hr) hf.1 hg.1 hi hf.2.1 hg.2.1
    (fun _ h ↦ hf.2.2 _ (h.trans hi)) (fun _ h ↦ hg.2.2 _ (h.trans hi))

theorem Cap.smul (hf : Cap N A s r B f) (a : ℝ) :
    Cap N A s r (|a| * B) (fun u ↦ a*f u) := by
  refine ⟨?_,mul_nonneg (abs_nonneg _) hf.2.1,?_⟩
  · filter_upwards [hf.1] with y hy
    exact contDiffAt_const.mul hy
  intro i hi
  rw [hf.1.rc_scale hi,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2.2 _ hi) (abs_nonneg _)

#print axioms weight_one
#print axioms weight_pos
#print axioms weight_mono
#print axioms weight_pair
#print axioms rc_product_bound
#print axioms Cap.resize
#print axioms Cap.congr
#print axioms Cap.add
#print axioms Cap.mul
#print axioms Cap.smul
end Helmholtz.Concentration.BTwo.Ge
end
