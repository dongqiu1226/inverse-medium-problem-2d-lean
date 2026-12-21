import FinishATerms

/-! Exact linear operations on the truncated operator series. The
bound after addition is the sum of the two bounds. In particular
zero scalar coefficients need no division or separate case. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {m : ℝ → Plane → ℝ} {a b : Pair → ℝ} {h B C : ℝ}
    {F L N : ℕ} {X Y Z V : Op}

theorem Taylor.shift (p : Taylor m a b h L N F C X Y) (Z : Op) :
    Taylor m a b h L N F C (Z+X) (Z+Y) := by
  obtain ⟨u,hu,he⟩ := p
  refine ⟨u,hu,?_⟩
  rw [add_assoc Z Y,add_sub_add_left_eq_sub]
  exact he

theorem Taylor.add (p : Taylor m a b h L N F B X Y)
    (q : Taylor m a b h L N F C Z V) (hh : 0 < h) :
    Taylor m a b h L N F (B+C) (X+Z) (Y+V) := by
  obtain ⟨u,hu,h₁⟩ := p
  obtain ⟨v,hv,h₂⟩ := q
  refine ⟨fun i => u i + v i,?_,?_⟩
  · intro i hi
    obtain ⟨us,uc,ue⟩ := hu i hi
    obtain ⟨vs,vc,ve⟩ := hv i hi
    refine ⟨us.add vs,?_,?_⟩
    · apply HasCompactSupport.of_support_subset_isCompact (uc.isCompact.union vc.isCompact)
      intro z hz
      by_contra hn
      have ha : u i z = 0 := by
        by_contra he
        exact hn (Or.inl (subset_tsupport _ he))
      have hb : v i z = 0 := by
        by_contra he
        exact hn (Or.inr (subset_tsupport _ he))
      exact hz (by change (u i + v i) z = 0; rw [Pi.add_apply,ha,hb,add_zero])
    intro k hk z
    apply (ue k hk z).add (ve k hk z)
    change ‖iteratedFDeriv ℝ k ((u i ∘ scalePhase h)+(v i ∘ scalePhase h)) z‖ ≤ _
    rw [iteratedFDeriv_add_apply
      (contDiff_infty.mp (us.comp (scalePhase h).contDiff) k).contDiffAt
      (contDiff_infty.mp (vs.comp (scalePhase h).contDiff) k).contDiffAt]
    exact norm_add_le _ _
  have ht (i : ℕ) (hi : i ∈ Finset.range L) :
      gap h^(i+2) • leftComplex h (u i + v i) =
      gap h^(i+2) • leftComplex h (u i) + gap h^(i+2) • leftComplex h (v i) := by
    have hi' := Finset.mem_range.mp hi
    rw [complex_add hh (hu i hi').1 (hu i hi').2.1 (hv i hi').1 (hv i hi').2.1,smul_add]
  rw [Finset.sum_congr rfl ht,Finset.sum_add_distrib,add_add_add_comm Y V,add_mul]
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem Taylor.smul (p : Taylor m a b h L N F C X Y) (hh : 0 < h) (r : ℝ) :
    Taylor m a b h L N F (|r| * C) (r • X) (r • Y) := by
  obtain ⟨u,hu,he⟩ := p
  refine ⟨fun i => r • u i,?_,?_⟩
  · intro i hi
    obtain ⟨us,uc,ue⟩ := hu i hi
    refine ⟨us.const_smul r,?_,?_⟩
    · apply HasCompactSupport.of_support_subset_isCompact uc.isCompact
      intro z hz
      exact subset_tsupport _ (show u i z ≠ 0 from fun hn => hz (by change (r • u i) z = 0; rw [Pi.smul_apply,hn,smul_zero]))
    intro k hk z
    change LocalTerms _ _ _ _ _ _ _ _ _
      ‖iteratedFDeriv ℝ k (r • (u i ∘ scalePhase h)) z‖
    rw [iteratedFDeriv_const_smul_apply
      (contDiff_infty.mp (us.comp (scalePhase h).contDiff) k).contDiffAt,norm_smul,Real.norm_eq_abs]
    exact (ue k hk z).scale r
  have ht (i : ℕ) (hi : i ∈ Finset.range L) :
      gap h^(i+2) • leftComplex h (r • u i) = r • (gap h^(i+2) • leftComplex h (u i)) := by
    have hi' := Finset.mem_range.mp hi
    rw [complex_scale hh (hu i hi').1 (hu i hi').2.1,smul_comm]
  rw [Finset.sum_congr rfl ht,← Finset.smul_sum,← smul_add,← smul_sub,norm_smul,
    Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

end Helmholtz.StaticConstruction.Standard.Fixed
end
