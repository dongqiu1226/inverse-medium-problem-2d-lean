import FinishASlots

/-! From finite local Taylor terms to the seminorm convention of
the moving-wall argument. The bound on the number of leaves is
independent of the metric and of the symbol family. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {m : ℝ → Plane → ℝ} {a b : Pair → ℝ} {h B C t : ℝ}
    {z : Pair} {k j F L N : ℕ} {X Y : Op}

/-- Leibniz expansion of the k-th derivative of a coefficient of
formal order j. The contraction coefficients absorb bounded scalar
functions of the undifferentiated elliptic data. -/
def LocalTerms (m : ℝ → Plane → ℝ) (a b : Pair → ℝ) (h : ℝ) (z : Pair)
    (j k F : ℕ) (C t : ℝ) :=
  ∃ n : ℕ, ∃ c : Fin n → ℝ, ∃ d : Fin n → List Leaf,
    (∀ i, ∃ (u : Tree) (x p : ℕ), u.order = j ∧ u.leaves ≤ F ∧ x+p = k ∧
      Allocation u x p (d i)) ∧
    ∑ i, |c i| ≤ C ∧ t ≤ ∑ i, |c i| * size m a b h z (d i)

theorem LocalTerms.bound (q : LocalTerms m a b h z j k F C t)
    (r : InRange h) (p : Bounds m a b h B N) (hn : 2*j+k ≤ N) :
    Differential m h z j k (C*B^F) t := by
  obtain ⟨n,c,d,he,hc,ht⟩ := q
  have hb := zero_le_one.trans p.size
  refine ⟨n,fun i => c i * B^F,fun i => charges (d i),?_,?_,?_⟩
  · intro i
    obtain ⟨_,_,_,hj,_,hk,ha⟩ := he i
    exact ha.grading hk hj
  · simp only [abs_mul,abs_of_nonneg (pow_nonneg hb F),← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  apply ht.trans
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨u,x,w,hj,hf,hk,ha⟩ := he i
  have hl : (d i).length ≤ F := ha.length.trans_le hf
  have hd : ((d i).map Leaf.count).sum ≤ N := by
    apply ha.total.trans
    omega
  rw [abs_mul,abs_of_nonneg (pow_nonneg hb F),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hm := size_bound r p z (d i) hd
  have hn' : 0 ≤ ((charges (d i)).map (Jet.size m h z)).prod := by
    have hp := (size_nonneg (d i)).trans hm
    by_contra! ht
    exact (mul_neg_of_pos_of_neg (pow_pos (zero_lt_one.trans_le p.size) (d i).length) ht).not_ge hp
  exact hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.size hl) hn')

/-- Unscaled finite Taylor remainder. This contains no gain for
positive derivatives and no prescribed truncation length. -/
def Taylor (m : ℝ → Plane → ℝ) (a b : Pair → ℝ) (h : ℝ) (L N F : ℕ)
    (C : ℝ) (X Y : Op) :=
  ∃ u : ℕ → Symbol,
    (∀ i < L, ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i) ∧
      ∀ k ≤ N, ∀ z, LocalTerms m a b h z (i+2) k F C
        ‖iteratedFDeriv ℝ k (u i ∘ scalePhase h) z‖) ∧
    ‖X-(Y + ∑ i ∈ Finset.range L, gap h^(i+2) • leftComplex h (u i))‖ ≤ C*gap h^(L+2)

theorem Taylor.series (u : Taylor m a b h L N F C X Y) (r : InRange h)
    (p : Bounds m a b h B (2*(L+2)+N)) (hc : 0 ≤ C) :
    Series m h L N (C*B^F) X Y := by
  obtain ⟨v,hv,he⟩ := u
  refine ⟨v,?_,he.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hc (one_le_pow₀ p.size)) (r.step _).1)⟩
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := hv i hi
  exact ⟨h₁,h₂,fun k hk z => (h₃ k hk z).bound r p (by omega)⟩

end Helmholtz.StaticConstruction.Standard.Fixed
end
