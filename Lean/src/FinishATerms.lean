import FinishATaylor

/-! Addition of finite Taylor coefficients. The two summands need
not have the same list of derivatives or coordinates. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Test
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {m : ℝ → Plane → ℝ} {a b : Pair → ℝ} {h B C t u : ℝ}
    {z : Pair} {k j F L N : ℕ}

theorem local_of_fintype {ι : Type} [Fintype ι] (c : ι → ℝ) (d : ι → List Leaf)
    (he : ∀ i, ∃ (v : Tree) (x p : ℕ), v.order = j ∧ v.leaves ≤ F ∧ x+p = k ∧
      Allocation v x p (d i))
    (hc : ∑ i, |c i| ≤ C) (ht : t ≤ ∑ i, |c i| * size m a b h z (d i)) :
    LocalTerms m a b h z j k F C t := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,fun i => c (e i),fun i => d (e i),fun i => he (e i),?_,?_⟩
  · rw [Equiv.sum_comp e (fun i => |c i|)]
    exact hc
  rw [Equiv.sum_comp e (fun i => |c i| * size m a b h z (d i))]
  exact ht

theorem LocalTerms.add (p : LocalTerms m a b h z j k F B t)
    (q : LocalTerms m a b h z j k F C u) {w : ℝ} (hw : w ≤ t+u) :
    LocalTerms m a b h z j k F (B+C) w := by
  obtain ⟨r,c,d,he,hc,ht⟩ := p
  obtain ⟨s,c',d',he',hc',hu⟩ := q
  refine local_of_fintype (Sum.elim c c') (Sum.elim d d') ?_ ?_ ?_
  · rintro (i|i)
    · exact he i
    exact he' i
  · rw [Fintype.sum_sum_type]
    exact add_le_add hc hc'
  rw [Fintype.sum_sum_type]
  exact hw.trans (add_le_add ht hu)

theorem LocalTerms.scale (p : LocalTerms m a b h z j k F C t) (r : ℝ) :
    LocalTerms m a b h z j k F (|r| * C) (|r| * t) := by
  obtain ⟨n,c,d,he,hc,ht⟩ := p
  refine ⟨n,fun i => r*c i,d,he,?_,?_⟩
  · simp only [abs_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  simp only [abs_mul,mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem limit_of_compact {f : Pair → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : ∃ R, Limited R f := by
  obtain ⟨R,hR⟩ := hs.isCompact.isBounded.exists_norm_le
  refine ⟨R,hf,?_⟩
  intro z hz
  by_contra hn
  exact hz.not_ge (hR z (subset_tsupport _ hn))

theorem compact_part (L : ℂ →L[ℝ] ℝ) {f : Symbol} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : ∃ R, Limited R (L ∘ f) := by
  apply limit_of_compact (L.contDiff.comp hf)
  apply HasCompactSupport.of_support_subset_isCompact hs.isCompact
  intro z hz
  exact subset_tsupport _ (show f z ≠ 0 from fun he => hz (by rw [Function.comp_apply,he,map_zero]))

theorem complex_add (hh : 0 < h) {f g : Symbol} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (ht : HasCompactSupport g) :
    leftComplex h (f+g) = leftComplex h f + leftComplex h g := by
  have step (L : ℂ →L[ℝ] ℝ) :
      action h (L ∘ (f+g)) = action h (L ∘ f) + action h (L ∘ g) := by
    obtain ⟨R,hR⟩ := compact_part L hf hs
    obtain ⟨S,hS⟩ := compact_part L hg ht
    have he : L ∘ (f+g) = L ∘ f + L ∘ g := by
      funext z
      simp [Function.comp_def]
    rw [he,action_add hh (hR.extend (le_max_left R S)) (hS.extend (le_max_right R S))]
  unfold leftComplex
  change action h (Complex.reCLM ∘ (f+g)) + Complex.I • action h (Complex.imCLM ∘ (f+g)) = _
  rw [step,step,smul_add,add_add_add_comm]
  <;> rfl

theorem complex_scale (hh : 0 < h) {f : Symbol} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (r : ℝ) : leftComplex h (r • f) = r • leftComplex h f := by
  have step (L : ℂ →L[ℝ] ℝ) :
      action h (L ∘ (r • f)) = r • action h (L ∘ f) := by
    obtain ⟨R,hR⟩ := compact_part L hf hs
    have he : L ∘ (r • f) = r • (L ∘ f) := by
      funext z
      exact map_smul L r (f z)
    rw [he,action_smul hh hR]
  unfold leftComplex
  change action h (Complex.reCLM ∘ (r • f)) +
    Complex.I • action h (Complex.imCLM ∘ (r • f)) = _
  rw [step,step,smul_comm Complex.I r,← smul_add]
  <;> rfl

end Helmholtz.StaticConstruction.Standard.Fixed
end
