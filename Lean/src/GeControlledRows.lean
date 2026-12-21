import GeRowEstimate

/-!
Appendix B.2, lines 2990–2999. Classification C.
Finite induction through the full number of mixed derivatives allowed
by the paper. The constants depend on N, the lower variation bound
and the given metric bound. No hidden dependence on the current
variation, h or endpoints is allowed.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def rowCost (N : ℕ) (B C : ℝ) : ℕ → ℝ
  | 0 => C
  | k+1 => chainCost N B (rowCost N B C k)

variable {J N k i : ℕ} {s B C A h : ℝ} {M : MetricFamily} {y : ℝ → Plane}
  {w : Indices}

theorem rowCost_lower (N : ℕ) (hB : 0 ≤ B) (hC : 0 ≤ C) (k : ℕ) :
    C ≤ rowCost N B C k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (chainCost_lower N hB (hC.trans ih))

theorem rowCost_step (N : ℕ) (hB : 0 ≤ B) (hC : 0 ≤ C) (k : ℕ) :
    rowCost N B C k ≤ rowCost N B C (k+1) :=
  chainCost_lower N hB (hC.trans (rowCost_lower N hB hC k))

theorem advance_row (hc : WindowC (J+3) M)
    (hy : MovingAt N A s B h y) (hz : y s ∈ U) (hs : s ∈ Window)
    (hh : 0 < h) (hk : k+1 ≤ N) (hn : k+1+i+w.length ≤ J+2) :
    |rc (clocked M h y i w) s (k+1)| ≤ |rc (rowRate M h y i w) s k| := by
  have ht := hc.defect_at hz hs
  have hd : deriv (clocked M h y i w) =ᶠ[𝓝 s] rowRate M h y i w := by
    have hq : ContinuousAt (fun u ↦ (y u,u)) s :=
      hy.1.at_point.continuousAt.prodMk continuousAt_id
    filter_upwards [hy.1.around,hq.eventually ht.around] with u hu hv
    exact (row_rate hv (by omega : i+w.length+1 ≤ J+3) (hu.diff (by omega)) hh).deriv
  rw [← rc_congr hd,rc_shift,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((k+1:ℕ):ℝ))]
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (show 1 ≤ k+1 by omega))

theorem controlled_rows (hc : WindowC (J+3) M) (hb : smallRows J M C h)
    (hy : MovingAt N A s B h y) (hz : y s ∈ U) (hs : s ∈ Window)
    (hC : 0 ≤ C) (hh : 0 < h) (ha : 1 ≤ A) (hk : k ≤ N)
    (hi : k+i ≤ J+1) (hn : k+i+w.length ≤ J+2) :
    Cap N A s k (rowCost N B C k * h) (clocked M h y i w) := by
  have hB := hy.2.1
  have hb₀ := hC.trans (rowCost_lower N hB hC k)
  refine ⟨row_smooth (hc.defect_at hz hs) (by omega) (hy.1.mono hk) h,
    mul_nonneg hb₀ hh.le,?_⟩
  clear hb₀
  induction k generalizing i w with
  | zero =>
    intro j hj
    have he : j = 0 := by omega
    rw [he,rc_zero,rowCost]
    exact (hb i (by omega) w (by omega) _ hz s hs).trans
      (le_mul_of_one_le_right (mul_nonneg hC hh.le) (weight_one ha N 0))
  | succ k ih =>
    have get (j : ℕ) (v : Indices) (h₁ : k+j ≤ J+1) (h₂ : k+j+v.length ≤ J+2) :
        Cap N A s k (rowCost N B C k * h) (clocked M h y j v) := by
      have hk' : k ≤ N := by omega
      exact ⟨row_smooth (hc.defect_at hz hs) (by omega) (hy.1.mono hk') h,
        mul_nonneg (hC.trans (rowCost_lower N hB hC k)) hh.le,
        ih hk' h₁ h₂⟩
    intro j hj
    rcases eq_or_lt_of_le hj with ha'|ha'
    · subst j
      have h₀ := get (i+1) w (by omega) (by omega)
      have h₁ := get i (0::w) (by omega) (by simp; omega)
      have h₂ := get i (1::w) (by omega) (by simp; omega)
      have h₃ := rate_bound hy hh ha hk h₀ h₁ h₂
      rw [chainCost_scale] at h₃
      exact (advance_row hc hy hz hs hh hk hn).trans h₃
    · have h₀ := get i w (by omega) (by omega)
      have h₁ := mul_le_mul_of_nonneg_right (rowCost_step N hB hC k) hh.le
      exact (h₀.resize ha le_rfl h₁).2.2 j (by omega)

#print axioms rowCost_lower
#print axioms rowCost_step
#print axioms advance_row
#print axioms controlled_rows
end Helmholtz.Concentration.BTwo.Ge
end
