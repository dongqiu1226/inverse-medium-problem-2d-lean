import CnClassicalSobolev

/-!
Paper Lemma 2.1, lines 174–180, 394–402 and Appendix A. The C¹,¹ branch only uses the Lipschitz seminorm of the gradient. The Sobolev branch uses its continuous representative and the transform on line 664.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace


open Evolution

def MetricClass (m : Fn) (M : ℝ) :=
  (ContDiff ℝ 1 (contrast m) ∧ ∀ x y : Plane,
    ‖fderiv ℝ (contrast m) x-fderiv ℝ (contrast m) y‖ ≤ M*‖x-y‖) ∨
  (Continuous m ∧ Sobolev (5/2) (lifted (contrast m)) M)

variable {m : Fn} {M a b : ℝ}

theorem contrast_add (m : Fn) : (fun x ↦ contrast m x+1) = m :=
  funext fun x ↦ sub_add_cancel _ _

theorem metric_regular (hE : HolderEmbedding) (ha : 0 < a)
    (hp : ∀ x, a ≤ m x) (hb : ∀ x, m x ≤ b) (hf : flatOutside m 1)
    (h : MetricClass m M) :
    ContDiff ℝ 1 m ∧ ((∃ C, Coefficient m C) ∨ (Continuous m ∧ Hfive (contrast m) M)) := by
  have h₀ (hd : ContDiff ℝ 1 (contrast m)) : ContDiff ℝ 1 m := by
    have he : ContDiff ℝ 1 (fun x ↦ contrast m x+1) := hd.add contDiff_const
    rwa [contrast_add] at he
  rcases h with ⟨hd,hL⟩ | ⟨hc,hw⟩
  · obtain ⟨C,hm⟩ := first_bounds ha hp hb hf (h₀ hd)
    have he (x : Plane) : fderiv ℝ m x = fderiv ℝ (contrast m) x := by
      have hu : HasFDerivAt (fun y ↦ contrast m y+1) (fderiv ℝ (contrast m) x) x :=
        ((hd.differentiable one_ne_zero x).hasFDerivAt.add_const 1)
      rw [contrast_add] at hu
      exact hu.fderiv
    refine ⟨h₀ hd,Or.inl ⟨max C M,hm.one.trans (le_max_left _ _),
      (h₀ hd).differentiable one_ne_zero,hm.pos,
      fun x ↦ (hm.upper x).trans (le_max_left _ _),
      fun x ↦ (hm.inv x).trans (le_max_left _ _),
      fun x ↦ (hm.grad x).trans (le_max_left _ _),?_⟩⟩
    intro x y
    rw [he,he]
    exact (hL x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · have h₁ : Continuous (contrast m) := hc.sub continuous_const
    have h₂ := compact_contrast hf
    exact ⟨h₀ (hE _ _ h₁ h₂ hw).1,Or.inr ⟨hc,from_unitary h₁ h₂ hw⟩⟩

theorem lemma_2_1 (hP₀ : LinearPeano) (hT : SurfaceTheorem) (hD : SignedCollar)
    (hi : Inversion) (hP : Plancherel) (hS : PartialSchwartz)
    (hd : Differentiation) (hc : Convolution) (hD' : SmoothDerivative)
    (hE : HolderEmbedding) (hC : SmoothComposition)
    (ha : 0 < a) (hp : ∀ x, a ≤ m x) (hb : ∀ x, m x ≤ b)
    (hf : flatOutside m 1) (h : MetricClass m M) :
    MetricFlow m ∧ CompleteFlow m ∧ (Nontrapping m → LocalPotential m) := by
  obtain ⟨h₁,h₂⟩ := metric_regular hE ha hp hb hf h
  obtain ⟨C,hm⟩ := first_bounds ha hp hb hf h₁
  obtain ⟨h₃,h₄⟩ := metric_class hP₀ hT hD hi hP hS hd hc hD'
    (from_holder hE) (from_composition hC) ha hp hb hf h₂
  exact ⟨metric_flow hm h₁ h₃,h₃,fun hn ↦ h₄ (fun R _ ↦ hn.leaves_disk hm h₁ R)⟩

#print axioms contrast_add
#print axioms metric_regular
#print axioms lemma_2_1

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
