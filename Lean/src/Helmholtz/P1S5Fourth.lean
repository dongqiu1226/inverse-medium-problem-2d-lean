import Helmholtz.P1S5Half

/-!
Class C, Lemma 5.5, source/main.tex 1659–1663.
Construct the symbol n^(1/4)-1 on the full plane. Compact support
follows from the exterior condition on Data.Medium. The derivative
budget depends only on the lower and upper bounds and the C⁴ prior.
-/
noncomputable section
namespace Helmholtz.P1S5Symbol
open Helmholtz.Data MeasureTheory FourierTransform Real Filter Metric Set
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open scoped ContDiff
set_option maxHeartbeats 1400000

def Regular (c R B : ℝ) (n : Medium) :=
  ContDiff ℝ 4 n.n ∧ (∀ x, n.n x ∈ Icc c R) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ i n.n x‖ ≤ B

def rootPart (t : ℝ) : ℂ := (√(√t) : ℝ) - (1:ℂ)
def symbol (n : Medium) := rootPart ∘ n.n

theorem root_smooth {c R : ℝ} (hc : 0 < c) : ContDiffOn ℝ 4 rootPart (Icc c R) := by
  have h₁ : ContDiffOn ℝ 4 (fun t : ℝ => √t) (Icc c R) :=
    contDiffOn_id.sqrt (fun t ht => (hc.trans_le ht.1).ne')
  have h₂ := h₁.sqrt (fun t ht => (Real.sqrt_pos.mpr (hc.trans_le ht.1)).ne')
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h₂).sub contDiffOn_const

theorem root_bounds {c R : ℝ} (hc : 0 < c) (hr : c < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ 4, ∀ t ∈ Icc c R,
      ‖iteratedFDerivWithin ℝ i rootPart (Icc c R) t‖ ≤ C := by
  have h (j : Fin 5) : ∃ M : ℝ, ∀ t ∈ Icc c R,
      ‖iteratedFDerivWithin ℝ j.val rootPart (Icc c R) t‖ ≤ M := by
    have hj : j.val ≤ 4 := Nat.le_of_lt_succ j.isLt
    exact isCompact_Icc.exists_bound_of_continuousOn
      ((root_smooth hc).continuousOn_iteratedFDerivWithin
        (by exact_mod_cast hj) (uniqueDiffOn_Icc hr))
  choose M hM using h
  refine ⟨∑ j : Fin 5, |M j|,by positivity,?_⟩
  intro i hi t ht
  let j : Fin 5 := ⟨i,by omega⟩
  exact (hM j t ht).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun l => |M l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j)))

theorem symbol_support (n : Medium) : tsupport (symbol n) ⊆ closedBall (0:Plane) 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  apply hx
  simp [symbol,rootPart,n.exterior x h.le]

theorem symbol_compact (n : Medium) : HasCompactSupport (symbol n) :=
  (isCompact_closedBall (0:Plane) 1).of_isClosed_subset (isClosed_tsupport _) (symbol_support n)

theorem symbol_budget {n : Medium} (hd : ContDiff ℝ 4 (symbol n))
    {j : ℕ} (hj : j ≤ 4) {C : ℝ} (hb : ∀ x, ‖iteratedFDeriv ℝ j (symbol n) x‖ ≤ C) :
    (∫ x, ‖iteratedFDeriv ℝ j (symbol n) x‖) ≤ volume.real (closedBall (0:Plane) 1)*C := by
  let K := closedBall (0:Plane) 1
  have hk : IsCompact K := isCompact_closedBall _ _
  have hi : Integrable (fun y => ‖iteratedFDeriv ℝ j (symbol n) y‖) :=
    ((hd.continuous_iteratedFDeriv
    (by exact_mod_cast hj)).integrable_of_hasCompactSupport ((symbol_compact n).iteratedFDeriv j)).norm
  have hc : Integrable (K.indicator (fun _ => C)) :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  refine (integral_mono hi hc ?_).trans ?_
  · intro x
    by_cases hx : x ∈ K
    · simpa only [indicator_of_mem hx] using hb x
    have hz : iteratedFDeriv ℝ j (symbol n) x = 0 := by
      by_contra h
      exact hx (symbol_support n (support_iteratedFDeriv_subset j h))
    simp [indicator_of_notMem hx,hz]
  rw [integral_indicator hk.measurableSet,setIntegral_const,smul_eq_mul]

theorem uniform_symbol {c R B : ℝ} (hc : 0 < c) (hr : c < R) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, Regular c R B n → Symbol (symbol n) D := by
  obtain ⟨C,hC,hg⟩ := root_bounds hc hr
  let K := closedBall (0:Plane) 1
  refine ⟨volume.real K * (24 * C * B^4),by positivity,?_⟩
  intro n hn
  have hs : ContDiffOn ℝ 4 rootPart (Icc c R) := root_smooth hc
  have hd : ContDiff ℝ 4 (symbol n) := hs.comp_contDiff hn.1 hn.2.1
  refine ⟨hd,symbol_compact n,fun j hj => symbol_budget hd hj ?_⟩
  intro x
  have hf (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ j) : ‖iteratedFDeriv ℝ i n.n x‖ ≤ B^i :=
    (hn.2.2 i hi (hi'.trans hj) x).trans (le_self_pow₀ hB (by omega))
  have ht : Set.range n.n ⊆ Icc c R := Set.range_subset_iff.mpr hn.2.1
  have hu := norm_iteratedFDeriv_comp_le' ht (uniqueDiffOn_Icc hr) hs hn.1
    (by exact_mod_cast hj : (j:ℕ∞ω) ≤ 4) x
    (fun i hi => hg i (hi.trans hj) _ (hn.2.1 x)) hf
  have hfac : (j.factorial:ℝ) ≤ 24 := by interval_cases j <;> norm_num [Nat.factorial]
  exact hu.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC)
    (pow_le_pow_right₀ hB hj) (by positivity) (by positivity))

#print axioms root_smooth
#print axioms root_bounds
#print axioms symbol_support
#print axioms symbol_compact
#print axioms symbol_budget
#print axioms uniform_symbol
end Helmholtz.P1S5Symbol
end
