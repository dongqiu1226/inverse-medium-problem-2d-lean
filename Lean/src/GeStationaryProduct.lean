import GeStationaryPartition

/-!
Lemma 5.7, lines 1867–1876. Classification A/C.
Product integration for the actual plane and arclength measures,
including the absolute integrability needed for Fubini.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E]
  {μ : Measure D} {ν : Measure E} [SFinite μ] [SFinite ν]

theorem prod_integrable {K : Type*} [NormedField K] [MeasurableSpace K]
    [BorelSpace K] [SecondCountableTopology K]
    {f : D → K} {g : E → K} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable f μ) (hj : Integrable g ν) :
    Integrable (fun p : D × E ↦ f p.1*g p.2) (μ.prod ν) := by
  have hm : Measurable (fun p : D × E ↦ f p.1*g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact Filter.Eventually.of_forall fun x ↦ hj.const_mul (f x)
  · simp only [norm_mul,integral_const_mul]
    exact hi.norm.mul_const _

theorem separated_integral {f : D → ℂ} {g : E → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable f μ) (hj : Integrable g ν) :
    (∫ p : D × E, f p.1*g p.2 ∂μ.prod ν) = (∫ x, f x ∂μ)*(∫ y, g y ∂ν) := by
  rw [integral_prod _ (prod_integrable hf hg hi hj)]
  simp_rw [integral_const_mul,integral_mul_const]

theorem conj_meas {f : D → ℂ} (hf : Measurable f) : Measurable (fun x ↦ conj (f x)) :=
  Complex.continuous_conj.measurable.comp hf

theorem conj_int {f : D → ℂ} (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (fun x ↦ conj (f x)) μ := by
  refine hi.norm.mono' (conj_meas hf).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ (Complex.norm_conj (f x)).le

theorem integral_conjugate (f : D → ℂ) (μ : Measure D) :
    (∫ x, conj (f x) ∂μ) = conj (∫ x, f x ∂μ) := by
  exact integral_conj

theorem norm_square_integral {f : D → ℂ}
    (hf : Measurable f) (hi : Integrable f μ) :
    (∫ p : D × D, f p.1*conj (f p.2) ∂μ.prod μ) = (‖∫ x, f x ∂μ‖^2:ℝ) := by
  have he := separated_integral hf (conj_meas hf) hi (conj_int hf hi)
  rw [he,integral_conjugate,Complex.mul_conj,Complex.sq_norm]

#print axioms prod_integrable
#print axioms separated_integral
#print axioms conj_meas
#print axioms conj_int
#print axioms integral_conjugate
#print axioms norm_square_integral
end Helmholtz.Paper.Stationary
end
