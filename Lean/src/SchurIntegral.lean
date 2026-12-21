import SchurMass

/- Return to the ordinary absolute integral and a complex quadratic
form. The finite bound is proved on the same product measure. A
measurable representative of the L² test function is used here. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.LocalResolvent
open Virial

open scoped ENNReal ComplexConjugate
variable {μ : Measure Plane} [SFinite μ]

theorem absolute_estimate {W : Plane × Plane → ℝ} {D : ℝ}
    (hw : Measurable W) (hp : ∀ z, 0 ≤ W z) (hd : 0 ≤ D)
    (hr : rowCap μ W D) (hc : rowCap μ (fun z => W z.swap) D)
    {f : Wave} (hf : Measurable f) (hi : Integrable (fun x => ‖f x‖^2) μ) :
    Integrable (absForm W f) (μ.prod μ) ∧
      (∫ z, absForm W f z ∂μ.prod μ) ≤ D * (∫ x, ‖f x‖^2 ∂μ) := by
  have hu := schur_lintegral hw hp hr hc hf
  have hnon : 0 ≤ᵐ[μ.prod μ] absForm W f :=
    Eventually.of_forall fun z => mul_nonneg (mul_nonneg (hp z) (norm_nonneg _)) (norm_nonneg _)
  have hm : Measurable (absForm W f) := by
    exact (hw.mul (hf.comp measurable_fst).norm).mul (hf.comp measurable_snd).norm
  have he : lnon μ f = ENNReal.ofReal (∫ x, ‖f x‖^2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)).symm
  rw [he,mul_comm,← ENNReal.ofReal_mul hd] at hu
  have hfin := lt_of_le_of_lt hu (ENNReal.ofReal_lt_top)
  have ha := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hnon).mp hfin.ne
  refine ⟨ha,?_⟩
  have hv : 0 ≤ D * (∫ x, ‖f x‖^2 ∂μ) := mul_nonneg hd
    (integral_nonneg fun _ => sq_nonneg _)
  rw [integral_eq_lintegral_of_nonneg_ae hnon hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hv)

def formIntegrand (K : Plane × Plane → ℂ) (f : Wave) (z : Plane × Plane) :=
  conj (f z.1) * K z * f z.2

theorem schur_integral {K : Plane × Plane → ℂ} {D : ℝ}
    (hk : Measurable K) (hd : 0 ≤ D)
    (hr : rowCap μ (fun z => ‖K z‖) D)
    (hc : rowCap μ (fun z => ‖K z.swap‖) D)
    {f : Wave} (hf : Measurable f) (hi : Integrable (fun x => ‖f x‖^2) μ) :
    Integrable (formIntegrand K f) (μ.prod μ) ∧
      ‖∫ z, formIntegrand K f z ∂μ.prod μ‖ ≤ D * (∫ x, ‖f x‖^2 ∂μ) := by
  obtain ⟨ha,hb⟩ := absolute_estimate hk.norm (fun z => norm_nonneg _) hd hr hc hf hi
  have hm : Measurable (formIntegrand K f) := by
    exact (((Complex.continuous_conj.measurable.comp (hf.comp measurable_fst)).mul hk).mul
      (hf.comp measurable_snd))
  have he (z : Plane × Plane) : ‖formIntegrand K f z‖ = absForm (fun t => ‖K t‖) f z := by
    rw [formIntegrand,norm_mul,norm_mul,Complex.norm_conj,absForm]
    ring
  refine ⟨ha.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => (he z).le),?_⟩
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [he]
  exact hb

theorem transpose_cap {W : Plane × Plane → ℝ} {D : ℝ}
    (hr : rowCap μ W D)
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, W (x,y) = W (y,x)) :
    rowCap μ (fun z => W z.swap) D := by
  filter_upwards [hr,hs] with x hx he
  have he' : (fun y => W (x,y)) =ᵐ[μ] fun y => W (y,x) := he
  exact ⟨hx.1.congr he',(integral_congr_ae he').symm.trans_le hx.2⟩

#print axioms absolute_estimate
#print axioms schur_integral
#print axioms transpose_cap
end Helmholtz.Concentration.LocalResolvent
end
