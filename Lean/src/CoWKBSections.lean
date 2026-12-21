import CoWKBInteriors

/-! Paper 1539–1540. The norm estimate is first proved on each source
section. Joint integration of a nonnegative measurable square avoids
any assumption of integrability of the conclusion. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f g : X → ℂ} {A B : ℝ}

def squareBound (μ : Measure X) (f : X → ℂ) (A : ℝ) : Prop :=
  Integrable (fun x ↦ ‖f x‖^2) μ ∧ (∫ x, ‖f x‖^2 ∂μ) ≤ A^2

theorem squareBound.max (hf : squareBound μ f A)
    {g : X → ℂ} (hm : AEStronglyMeasurable g μ) (hb : 0 ≤ B)
    (he : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖+B) :
    squareBound μ g (Real.sqrt (2*A^2 + 2*B^2*(μ Set.univ).toReal)) := by
  let H := fun x ↦ 2*‖f x‖^2 + 2*B^2
  have hi : Integrable H μ := (hf.1.const_mul 2).add (integrable_const _)
  have hd : ∀ᵐ x ∂μ, ‖g x‖^2 ≤ H x := by
    filter_upwards [he] with x hx
    have hu := pow_le_pow_left₀ (norm_nonneg _) hx 2
    unfold H
    nlinarith [sq_nonneg (‖f x‖-B)]
  have hg : Integrable (fun x ↦ ‖g x‖^2) μ :=
    hi.mono' (hm.norm.pow 2) (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hd)
  refine ⟨hg,(integral_mono_ae hg hi hd).trans ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  unfold H
  rw [integral_add (hf.1.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,smul_eq_mul,Measure.real]
  nlinarith [hf.2]

theorem squareBound.scale {C : ℝ} (hf : squareBound μ f A) (h : A^2 ≤ C^2) :
    squareBound μ f C := ⟨hf.1,hf.2.trans h⟩

theorem squareBound.sections {R : X × Z → ℂ}
    (hmeas : AEStronglyMeasurable R (μ.prod ν))
    (h : ∀ᵐ z ∂ν, squareBound μ (fun x ↦ R (x,z)) A) :
    squareBound (μ.prod ν) R (Real.sqrt (ν Set.univ).toReal*A) := by
  let P : X × Z → ℝ := fun p ↦ ‖R p‖^2
  have hp : AEStronglyMeasurable P (μ.prod ν) := hmeas.norm.pow 2
  have he (x : X) (z : Z) : ‖P (x,z)‖ = P (x,z) :=
    Real.norm_of_nonneg (sq_nonneg _)
  have hn : ∀ᵐ z ∂ν, ‖∫ x, ‖P (x,z)‖ ∂μ‖ ≤ A^2 := by
    filter_upwards [h] with z hz
    simp_rw [he]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _))]
    exact hz.2
  have hi : Integrable P (μ.prod ν) := by
    rw [integrable_prod_iff' hp]
    exact ⟨h.mono (fun z hz ↦ hz.1),
      (integrable_const (A^2)).mono' hp.norm.prod_swap.integral_prod_right' hn⟩
  refine ⟨hi,?_⟩
  change (∫ x, P x ∂μ.prod ν) ≤ _
  rw [integral_prod_symm _ hi,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
  have hle := integral_mono_ae hi.integral_prod_right (integrable_const (A^2))
    (h.mono (fun z hz ↦ hz.2))
  simpa [Measure.real] using hle

#print axioms squareBound.max
#print axioms squareBound.scale
#print axioms squareBound.sections
end Helmholtz.Paper.WKB
end
