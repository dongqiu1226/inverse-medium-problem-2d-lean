import NextB2Normal
import Helmholtz.P1S5Closure

/-! C⁴ budgets for fixed cutoffs times scalar functions of the
metric. The estimates depend only on the compact prior. The cutoff
radius may be any chosen radius strictly inside the observation disk. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S5Symbol (Symbol Regular)
open MeasureTheory Set Filter Metric
open scoped Real ContDiff
set_option maxHeartbeats 1900000

variable {s : Survey} {f : Plane → ℝ} {φ : ℝ → ℂ} {c U R B D E : ℝ}

def mixedSymbol (f : Plane → ℝ) (φ : ℝ → ℂ) (n : Medium) (x : Plane) : ℂ :=
  (f x:ℂ)*φ (n.n x)

theorem compose_budget (hc : 0 < c) (hu : c < U) (hb : 1 ≤ B)
    (hφ : ContDiffOn ℝ 4 φ (Icc c U)) :
    ∃ M, 0 ≤ M ∧ ∀ n, Regular c U B n → ∀ j ≤ 4, ∀ x : Plane,
      ‖iteratedFDeriv ℝ j (φ ∘ n.n) x‖ ≤ M := by
  have h (j : Fin 5) : ∃ M : ℝ, ∀ t ∈ Icc c U,
      ‖iteratedFDerivWithin ℝ j.val φ (Icc c U) t‖ ≤ M := by
    have hj : j.val ≤ 4 := Nat.le_of_lt_succ j.isLt
    exact isCompact_Icc.exists_bound_of_continuousOn
      (hφ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hu))
  choose m hm using h
  let C := ∑ j : Fin 5, |m j|
  have hC : 0 ≤ C := by unfold C;positivity
  have hg (i : ℕ) (hi : i ≤ 4) (t : ℝ) (ht : t ∈ Icc c U) :
      ‖iteratedFDerivWithin ℝ i φ (Icc c U) t‖ ≤ C := by
    let j : Fin 5 := ⟨i,by omega⟩
    exact (hm j t ht).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f:=fun l => |m l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j)))
  refine ⟨24*C*B^4,by positivity,?_⟩
  intro n hn j hj x
  have hf (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ j) : ‖iteratedFDeriv ℝ i n.n x‖ ≤ B^i :=
    (hn.2.2 i hi (hi'.trans hj) x).trans (le_self_pow₀ hb (by omega))
  have ht : Set.range n.n ⊆ Icc c U := Set.range_subset_iff.mpr hn.2.1
  have hcomp := norm_iteratedFDeriv_comp_le' ht (uniqueDiffOn_Icc hu) hφ hn.1
    (by exact_mod_cast hj : (j:ℕ∞ω) ≤ 4) x
    (fun i hi => hg i (hi.trans hj) _ (hn.2.1 x)) hf
  have hfac : (j.factorial:ℝ) ≤ 24 := by interval_cases j <;> norm_num [Nat.factorial]
  exact hcomp.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC)
    (pow_le_pow_right₀ hb hj) (by positivity) (by positivity))

theorem fixed_budget (hf : ContDiff ℝ 4 f) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ j ≤ 4, ∀ x ∈ closedBall (0:Plane) R,
      ‖iteratedFDeriv ℝ j (Complex.ofRealCLM ∘ f) x‖ ≤ M := by
  have hd : ContDiff ℝ 4 (Complex.ofRealCLM ∘ f) := Complex.ofRealCLM.contDiff.comp hf
  have h (j : Fin 5) : ∃ M : ℝ, ∀ x ∈ closedBall (0:Plane) R,
      ‖iteratedFDeriv ℝ j.val (Complex.ofRealCLM ∘ f) x‖ ≤ M := by
    have hj : j.val ≤ 4 := Nat.le_of_lt_succ j.isLt
    exact (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hd.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn
  choose m hm using h
  refine ⟨∑ j : Fin 5, |m j|,by positivity,?_⟩
  intro i hi x hx
  let j : Fin 5 := ⟨i,by omega⟩
  exact (hm j x hx).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f:=fun l => |m l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j)))

theorem integral_budget {p : SpectrumE} (hd : ContDiff ℝ 4 p)
    (hs : tsupport p ⊆ closedBall (0:Plane) R)
    {j : ℕ} (hj : j ≤ 4) (hb : ∀ x ∈ closedBall (0:Plane) R, ‖iteratedFDeriv ℝ j p x‖ ≤ D) :
    (∫ x, ‖iteratedFDeriv ℝ j p x‖) ≤ volume.real (closedBall (0:Plane) R)*D := by
  let K := closedBall (0:Plane) R
  have hk : IsCompact K := isCompact_closedBall _ _
  have hp : HasCompactSupport p := hk.of_isClosed_subset (isClosed_tsupport _) hs
  have hi : Integrable (fun x => ‖iteratedFDeriv ℝ j p x‖) := ((hd.continuous_iteratedFDeriv (by exact_mod_cast hj)).integrable_of_hasCompactSupport
    (hp.iteratedFDeriv j)).norm
  have hc : Integrable (K.indicator (fun _ => D)) :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  refine (integral_mono hi hc ?_).trans ?_
  · intro x
    by_cases hx : x ∈ K
    · simpa only [indicator_of_mem hx] using hb x hx
    have hz : iteratedFDeriv ℝ j p x = 0 := by
      by_contra h
      exact hx (hs (support_iteratedFDeriv_subset j h))
    simp [indicator_of_notMem hx,hz]
  rw [integral_indicator hk.measurableSet,setIntegral_const,smul_eq_mul]

theorem uniform_mixed (hc : 0 < c) (hu : c < U) (hb : 1 ≤ B)
    (hf : ContDiff ℝ 4 f) (hs : tsupport f ⊆ closedBall (0:Plane) R)
    (hφ : ContDiffOn ℝ 4 φ (Icc c U)) :
    ∃ D, 0 ≤ D ∧ ∀ n, Regular c U B n → Symbol (mixedSymbol f φ n) D := by
  obtain ⟨L,hL,hl⟩ := compose_budget hc hu hb hφ
  obtain ⟨A,hA,ha⟩ := fixed_budget hf R
  refine ⟨volume.real (closedBall (0:Plane) R)*(2^4*(A*L)),by positivity,?_⟩
  intro n hn
  have h₁ : ContDiff ℝ 4 (Complex.ofRealCLM ∘ f) := Complex.ofRealCLM.contDiff.comp hf
  have h₂ := hφ.comp_contDiff hn.1 hn.2.1
  have hd : ContDiff ℝ 4 (mixedSymbol f φ n) := h₁.mul h₂
  have hsup : tsupport (mixedSymbol f φ n) ⊆ closedBall (0:Plane) R := by
    refine Set.Subset.trans (closure_mono ?_) hs
    intro x hx he
    exact hx (by simp [mixedSymbol,he])
  refine ⟨hd,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsup,
    fun j hj => integral_budget hd hsup hj ?_⟩
  intro x hx
  refine (norm_iteratedFDeriv_mul_le h₁ h₂ x (n:=j) (by exact_mod_cast hj)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*(A*L) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha i (hi'.trans hj) x hx) (by positivity))
        (hl n hn (j-i) ((Nat.sub_le _ _).trans hj) x) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    _ = (2:ℝ)^j * (A*L) := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)

theorem symbol_grow {p : SpectrumE} (h : Symbol p D) (hle : D ≤ E) : Symbol p E :=
  ⟨h.1,h.2.1,fun i hi => (h.2.2 i hi).trans hle⟩

end Helmholtz.Simple.Upper.HalfOrder
end
