import FinishAFamily

/-! Use the same scalar left quantizer to bound both components of
the actual complex corrections. No second normalization of the
complex-valued amplitude is required. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {Q : Quantizer} {h C : ℝ} {N : ℕ} {f : Symbol}

def cost (L : ℂ →L[ℝ] ℝ) := ‖Complex.ofRealCLM.comp L‖

theorem component (p : Left Q) (r : InRange h) (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (L : ℂ →L[ℝ] ℝ)
    (hb : ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k (f ∘ scalePhase h) z‖ ≤ C) :
    Tested h N (cost L*C) univ (realSymbol (L ∘ f)) ∧
    Q h (realSymbol (L ∘ f)) = action h (L ∘ f) := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.exists_norm_le
  have hu : Limited R (L ∘ f) := by
    refine ⟨L.contDiff.comp hf,?_⟩
    intro z hz
    have he : f z = 0 := by
      by_contra hn
      exact hz.not_ge (hR z (subset_tsupport _ hn))
    rw [Function.comp_apply,he,map_zero]
  refine ⟨⟨Complex.ofRealCLM.contDiff.comp hu.smooth,subset_univ _,?_⟩,p.test r.1 hu⟩
  intro k hk z
  have hd := hf.comp (scalePhase h).contDiff
  exact ((Complex.ofRealCLM.comp L).norm_iteratedFDeriv_comp_left (hd.contDiffAt (x:=z))
    (n:=k) (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))).trans
    (mul_le_mul_of_nonneg_left (hb k hk z) (norm_nonneg _))

theorem calderon (g : Composition Q) (p : Left Q) : Calderon := by
  obtain ⟨j,c,hc,cv⟩ := g.cv
  have h₁ : 0 ≤ cost Complex.reCLM := norm_nonneg _
  have h₂ : 0 ≤ cost Complex.imCLM := norm_nonneg _
  refine ⟨j,c * (1+cost Complex.reCLM+cost Complex.imCLM),by positivity,?_⟩
  intro h hr f hf hk C hC hb
  have r : InRange h := hr
  have hu (L : ℂ →L[ℝ] ℝ) : ‖action h (L ∘ f)‖ ≤ c*(cost L*C) := by
    obtain ⟨ha,he⟩ := component p r hf hk L hb
    rw [← he]
    exact cv h r _ univ _ (mul_nonneg (norm_nonneg _) hC) ha
  unfold leftComplex
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  apply (add_le_add (hu Complex.reCLM) (hu Complex.imCLM)).trans
  nlinarith [mul_nonneg hc.le hC]

end Helmholtz.StaticConstruction.Standard.Fixed
end
