import FinishACalderon

/-! Lower to upper Gårding, with the same angular-frequency
convention as the CV estimate. The normalization fixes the symbol
seminorm at one before applying the scalar theorem. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open scoped ContDiff InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {Q : Quantizer} {h B : ℝ} {N : ℕ} {f : Pair → ℝ}

/-- Sharp Gårding for real nonnegative compact symbols,
[Z] Chapter 4, after unitary spatial dilation. -/
def Lower (Q : Quantizer) :=
  ∃ J : ℕ, ∃ D > (0:ℝ), ∀ h, InRange h → ∀ a : Pair → ℝ,
    PhaseBound J 1 h a → (∀ z, 0 ≤ a z) →
      ∀ u, -(D*gap h*‖u‖^2) ≤ form (Q h (realSymbol a)) u

theorem rescale (p : PhaseBound N B h f) (hb : 0 < B) :
    PhaseBound N 1 h ((-B⁻¹) • f) := by
  refine ⟨p.1.const_smul (-B⁻¹),?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact p.2.1.isCompact
    intro z hz
    exact subset_tsupport _ (show f z ≠ 0 from fun he => hz (by rw [Pi.smul_apply,he,smul_zero]))
  intro j hj z
  change ‖iteratedFDeriv ℝ j ((-B⁻¹) • (f ∘ scalePhase h)) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply
    (contDiff_infty.mp (p.1.comp (scalePhase h).contDiff) j).contDiffAt,norm_smul,
    norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hb.le),inv_mul_le_iff₀ hb,mul_one]
  exact p.2.2 _ hj z

theorem form_scale (b : ℝ) (A : Op) (u : State) : form (b • A) u = b * form A u := by
  rw [form,ContinuousLinearMap.smul_apply,← algebraMap_smul ℂ b (A u),inner_smul_right,form]
  simp [Complex.mul_re]

theorem sharp (p : Left Q) (l : Lower Q) : Sharp := by
  obtain ⟨J,D,hD,hl⟩ := l
  refine ⟨J,?_⟩
  intro B hB
  filter_upwards [eventually_ge_atTop (B*D)] with C hC
  filter_upwards [eventually_range] with h r f hf hn u
  obtain ⟨R,hR⟩ := hf.2.1.isCompact.isBounded.exists_norm_le
  have lim : Limited R f :=
    ⟨hf.1,fun z hz => by
      by_contra he
      exact hz.not_ge (hR z (subset_tsupport _ he))⟩
  have ht (z : Pair) : 0 ≤ ((-B⁻¹) • f) z := by
    rw [Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (hn z)
  have hq := hl h r _ (rescale hf hB) ht u
  unfold realSymbol at hq
  rw [p.test r.1 (lim.smul _),action_smul r.1 lim,form_scale,
    neg_mul,neg_le_neg_iff,inv_mul_le_iff₀ hB] at hq
  rw [← mul_assoc B _ (‖u‖^2),← mul_assoc B D _] at hq
  exact hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
    (gap_nonneg r.1)) (sq_nonneg _))

theorem rules {Q : Quantizer} (p : Left Q) (z : Composition Q) (f : Functional Q)
    (t : ScalarTaylor) (l : Lower Q) : StaticFacts :=
  staticFacts p z f t (calderon z p) (sharp p l)

#print axioms rules
end Helmholtz.StaticConstruction.Standard.Fixed
end
