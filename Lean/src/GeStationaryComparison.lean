import GeStationaryCoefficients

/-!
Lemma 5.7, lines 1850–1861 and 1891–1912. Classification C.
Use the radial Schur theorem only after proving both pointwise
kernel estimates. Quantifiers choose D before k, the member of the
metric class, the partition, the datum and the test.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

theorem stationary_comparison (ι : Type) [Fintype ι]
    {R A L c C : ℝ} (hR : 1 < R) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℝ, 1 ≤ k → ∀ F : Optics, ∀ χ : Cuts ι, ∀ Ω : ι → Set ℝ,
      F.Regular R A → PeriodicOptics F R L → ArcCover χ Ω L A → Geometry F R c →
      FinitePhase F Ω R L k (ampCost A) C →
      ∀ v : Input,
      finiteForm R (model F false false) v v ∧
      32*π*pairing (interior R) (model F false false) v v ≤
        D*((observed F R L k v)^2+k⁻¹*‖v‖^2) ∧
      ∀ (M : ℝ), 0 ≤ M → (∀ᵐ x ∂(volume : Measure Plane), |v x| ≤ M) →
        ∀ g : Scalar, Continuous g → HasCompactSupport g →
        |pairing (interior R) (normalKernel F) g v| ≤
          D*observed F R L k v*Real.sqrt (riesz R g) +
          D*k⁻¹*M*(∫ x, |g x|) := by
  obtain ⟨B,hB,hs⟩ := stationary_schur hR
  let E := uniformError (Fintype.card ι) L A c C
  let G := rieszBudget (Fintype.card ι) L A c C
  have he : 0 < E := error_pos _ _ _ hc hC
  have hG : 0 ≤ G := add_nonneg (mul_nonneg he.le (by norm_num)) (leadingBudget_pos hc).le
  have hp := (mul_pos he hB).le
  refine ⟨commonFactor (E*B) G,(factor_bounds hp).1,?_⟩
  intro k hk F χ Ω h hw hχ hg hf v
  have hk' := zero_lt_one.trans_le hk
  have hh (σ τ : Bool) := hs k hk E he.le (deviation F R L k χ σ τ)
    (deviation_measurable h hk hχ hg σ τ) (error_majorant h hw hχ hg hk hC hf σ τ)
  obtain ⟨hi,hb⟩ := (hh false false).1 v
  obtain ⟨hm,hu⟩ := weighted_upper h hχ hk v hi hb
  refine ⟨hm,scale_upper hp hk' hu,?_⟩
  intro M hM hv g ht hsup
  obtain ⟨hj,hd⟩ := (hh true false).2 g v M ht hsup hv
  obtain ⟨hj',hr⟩ := mixed_upper hR h hw hχ hg hk hC hf v ht hsup
  apply scale_test hp hG hk' (observed_nonneg F R L k v) hM
    (integral_nonneg (fun _ ↦ abs_nonneg _))
  rw [← model_pairing,(compare_model hj' hj).2]
  exact (abs_sub _ _).trans (add_le_add hr hd)

#print axioms stationary_comparison
end Helmholtz.Paper.Stationary
end
