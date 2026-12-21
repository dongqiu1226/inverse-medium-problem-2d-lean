import P1S5OuterRay
import Helmholtz.P1S5PhysicalClass

/-!
Class C. Lemma 5.9, source/main.tex 3118–3129, 3221–3225.
Obtain exactly the C² smallness needed for the ray estimates from
the prescribed sum of Hölder budgets. The derivative conversion is
adapted from OuTwoDerivatives.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.P1S5Flow
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000

variable {n : Medium} {N l : ℕ} {B β ε e : ℝ} {u : Helmholtz.Data.Medium}

theorem contrast_regular (hf : ContDiff ℝ N (fun z ↦ n z-1)) : ContDiff ℝ N n := by
  have he : n = fun z ↦ 1 + (n z-1) := by funext z; ring
  rw [he]
  exact contDiff_const.add hf

theorem contrast_positive_order (hf : ContDiff ℝ N (fun z ↦ n z-1)) {i : ℕ}
    (hi : i ≤ N) (hp : i ≠ 0) :
    iteratedFDeriv ℝ i (fun z ↦ n z-1) = iteratedFDeriv ℝ i n := by
  have hn : ContDiff ℝ i n := (contrast_regular hf).of_le (by exact_mod_cast hi)
  change iteratedFDeriv ℝ i (n-(fun _ ↦ (1:ℝ))) = _
  rw [iteratedFDeriv_sub hn contDiff_const,iteratedFDeriv_const_of_ne hp,sub_zero]

theorem small_mono (hu : u ∈ smallClass l β e) (he : e ≤ ε) : u ∈ smallClass l β ε := by
  obtain ⟨hs,hc,A,D,hD,hA,ha,hb⟩ := hu
  exact ⟨hs,hc,A,D,hD,hA.trans he,ha,hb⟩

theorem small_close (hu : u ∈ smallClass l β e) (hl : 2 ≤ l) :
    closeTwo u.n e ∧ flatHalf u.n := by
  obtain ⟨hs,hc,A,D,hD,hA,ha,_⟩ := hu
  have hn : ContDiff ℝ l u.n := contrast_regular hc
  refine ⟨⟨hn.of_le (by exact_mod_cast hl),?_⟩,?_⟩
  · intro z
    have hb (i : ℕ) (hi : i ≤ l) :
        ‖iteratedFDeriv ℝ i (fun y => u.n y - 1) z‖ ≤ e := by
      refine (ha i hi z).trans ?_
      have h0 : ∀ j ∈ Finset.range (l+1), 0 ≤ A j :=
        fun j hj => (norm_nonneg _).trans (ha j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) z)
      have ht := Finset.single_le_sum h0 (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      linarith
    have h0 := hb 0 (by omega)
    have h1 := hb 1 (by omega)
    have h2 := hb 2 hl
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h0
    rw [contrast_positive_order hc (by omega : 1 ≤ l) (by decide),norm_iteratedFDeriv_one] at h1
    rw [contrast_positive_order hc hl (by decide),← norm_iteratedFDeriv_fderiv (n:=1),
      norm_iteratedFDeriv_one] at h2
    exact ⟨h0,h1,h2⟩
  intro z hz
  by_contra h
  have ht := hs (subset_closure (show z ∈ Function.support (fun y => u.n y-1)
    from sub_ne_zero.mpr h))
  exact hz.not_ge (mem_closedBall_zero_iff.mp ht)

#print axioms contrast_regular
#print axioms contrast_positive_order
#print axioms small_mono
#print axioms small_close
end Helmholtz.Concentration.P1S5Geometry
end
