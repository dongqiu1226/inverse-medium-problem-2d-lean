import CnSobolevConverse

/-!
Appendix A, lines 2660–2680. Explicit classical inputs use the original plane Sobolev norm. Neither a uniform trace estimate, nor a smoothing scale, nor any geometric conclusion occurs in them.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace


def HolderEmbedding :=
  ∀ (f : Fn) (M : ℝ), Continuous f → HasCompactSupport f →
    Sobolev (5/2) (lifted f) M → ContDiff ℝ 1 f ∧
    ∃ L : ℝ, 0 < L ∧ ∀ x y : Plane,
      |f x-f y| ≤ L*‖x-y‖^(1/4:ℝ) ∧
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L*‖x-y‖^(1/4:ℝ)

def SmoothComposition :=
  ∀ (f : Fn) (M : ℝ), Continuous f → HasCompactSupport f →
    Sobolev (5/2) (lifted f) M →
    ∀ (J : Set ℝ), IsOpen J → (∀ x, f x ∈ J) →
    ∀ (g : ℝ → ℝ), ContDiffOn ℝ ∞ g J → g 0 = 0 →
      ∃ N : ℝ, Sobolev (5/2) (lifted (g ∘ f)) N

theorem from_holder (h : HolderEmbedding) : Embedding := by
  intro f M hf hs hu
  obtain ⟨hd,L,hL,h₀⟩ := h f _ hf hs (to_unitary hf hs hu)
  refine ⟨hd,L,hL,?_⟩
  intro x y r hr hxy
  have he : (r^4)^(1/4:ℝ) = r := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hr]
    norm_num
  have h₁ := Real.rpow_le_rpow (norm_nonneg _) hxy (by norm_num : (0:ℝ) ≤ 1/4)
  rw [he] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hL.le
  exact ⟨(h₀ x y).1.trans h₂,(h₀ x y).2.trans h₂⟩

theorem from_composition (h : SmoothComposition) : Composition := by
  intro f M hf hs hu J hJ hj g hg h₀
  obtain ⟨N,hn⟩ := h f _ hf hs (to_unitary hf hs hu) J hJ hj g hg h₀
  have hc : Continuous (g ∘ f) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hg.continuousOn.continuousAt (hJ.mem_nhds (hj x))).comp hf.continuousAt
  have hs' : HasCompactSupport (g ∘ f) := by
    apply hs.of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro p hp
    exact fun he ↦ hp (by simp only [Function.comp_apply,he,h₀])
  exact ⟨N,from_unitary hc hs' hn⟩

#print axioms from_holder
#print axioms from_composition

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
