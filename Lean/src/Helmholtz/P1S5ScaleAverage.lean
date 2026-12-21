import Helmholtz.P1S5Gauss

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
Fubini for the Gaussian representation, including signed data and
singularities on a null set. Used on physical pairs and frequencies.
-/
noncomputable section
namespace Helmholtz.P1S5Riesz
open Helmholtz.Data MeasureTheory Filter
set_option maxHeartbeats 900000

theorem scale_average {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X → ℝ} {z : X → Plane}
    (hf : Measurable f) (hz : Measurable z) (hn : ∀ᵐ x ∂μ, z x ≠ 0)
    (hi : Integrable (fun x => f x * ‖z x‖⁻¹) μ) :
    (∫ x, f x * ‖z x‖⁻¹ ∂μ) = ∫ s, ∫ x, f x * kernel s (z x) ∂μ := by
  let A := fun p : X × ℝ => f p.1 * kernel p.2 (z p.1)
  have hm : AEStronglyMeasurable A (μ.prod volume) :=
    ((hf.comp measurable_fst).mul (kernel_cont.measurable.comp
      (measurable_snd.prodMk (hz.comp measurable_fst)))).aestronglyMeasurable
  have hv : Integrable A (μ.prod volume) := by
    apply (integrable_prod_iff hm).mpr
    constructor
    · filter_upwards [hn] with x hx
      exact (kernel_average hx).1.const_mul (f x)
    refine hi.norm.congr ?_
    filter_upwards [hn] with x hx
    change ‖f x * ‖z x‖⁻¹‖ = ∫ s, ‖f x * kernel s (z x)‖
    simp only [norm_mul,Real.norm_of_nonneg (kernel_pos _ _).le,integral_const_mul,
      (kernel_average hx).2,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z x‖⁻¹)]
  calc
    _ = ∫ x, ∫ s, f x * kernel s (z x) ∂volume ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hn] with x hx
      rw [integral_const_mul,(kernel_average hx).2]
    _ = _ := integral_integral_swap hv

#print axioms scale_average
end Helmholtz.P1S5Riesz
end
