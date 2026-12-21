import CircularComparison

/-!
Lemma 5.1. A scalar angular series on a finite-measure physical region
gives a genuine L²-valued expansion. The majorants are summed before the
angular variable is chosen. The exceptional set may depend on the angle.
-/
noncomputable section
namespace Helmholtz.Simple.CircularData
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift
open scoped ComplexConjugate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem omitted {a : ℤ → ℂ} {b : ℤ → ℝ} {y : ℂ}
    (h : HasSum a y) (hb : Summable b) (hdom : ∀ i, ‖a i‖ ≤ b i)
    (I : Finset ℤ) :
    ‖y - ∑ i ∈ I, a i‖ ≤ (∑' i, b i) - ∑ i ∈ I, b i := by
  have ha : Tendsto (fun J : Finset ℤ => ∑ i ∈ J, a i) atTop (𝓝 y) := h
  have hc : Tendsto (fun J : Finset ℤ => ∑ i ∈ J, b i) atTop (𝓝 (∑' i, b i)) := hb.hasSum
  refine le_of_tendsto_of_tendsto ((ha.sub_const _).norm) (hc.sub_const _) ?_
  filter_upwards [eventually_ge_atTop I] with J hJ
  rw [← Finset.sum_sdiff_eq_sub hJ,← Finset.sum_sdiff_eq_sub hJ]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hdom i))

theorem finite_norm {f : Lp ℂ 2 μ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ Real.sqrt (μ.real univ)*C := by
  have he : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) f f
  have hb : ‖f‖^2 ≤ (Real.sqrt (μ.real univ)*C)^2 := by
    rw [he,mul_pow,Real.sq_sqrt (by positivity)]
    have hh : (∫ x, ‖f x‖^2 ∂μ) ≤ ∫ _x, C^2 ∂μ := by
      refine integral_mono_ae (Lp.memLp f).norm.integrable_sq (integrable_const _) ?_
      filter_upwards [h] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    simpa only [integral_const,smul_eq_mul] using hh
  nlinarith [show 0 ≤ Real.sqrt (μ.real univ)*C by positivity,norm_nonneg f]

theorem vector_sum {A : ℤ → Lp ℂ 2 μ} {F : Lp ℂ 2 μ} {b : ℤ → ℝ}
    (hb : Summable b) (h₀ : ∀ i, 0 ≤ b i)
    (ha : ∀ i, ∀ᵐ x ∂μ, ‖A i x‖ ≤ b i)
    (hf : ∀ᵐ x ∂μ, HasSum (fun i => A i x) (F x)) : HasSum A F := by
  have hall : ∀ᵐ x ∂μ, ∀ i, ‖A i x‖ ≤ b i := ae_all_iff.mpr ha
  have ht : Tendsto (fun I : Finset ℤ => ∑ i ∈ I, b i) atTop (𝓝 (∑' i, b i)) := hb.hasSum
  have htail : Tendsto (fun I : Finset ℤ =>
      Real.sqrt (μ.real univ) * ((∑' i, b i) - ∑ i ∈ I, b i)) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using
      ((tendsto_const_nhds (x := ∑' i, b i)).sub ht).const_mul (Real.sqrt (μ.real univ))
  change Tendsto (fun I : Finset ℤ => ∑ i ∈ I, A i) atTop (𝓝 F)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [htail.eventually (Iio_mem_nhds hε)] with I hi
  rw [dist_eq_norm,norm_sub_rev]
  refine lt_of_le_of_lt (finite_norm (sub_nonneg.mpr
    (hb.sum_le_tsum I (fun i _ => h₀ i))) ?_) hi
  filter_upwards [hall,hf,Lp.coeFn_sub F (∑ i ∈ I, A i),
    Lp.coeFn_fun_finsetSum I A] with x hx hy he he'
  rw [he,Pi.sub_apply,he']
  exact omitted hy hb hx I

theorem scalar_expansion {A : ℤ → Lp ℂ 2 μ} {f : ℝ → Lp ℂ 2 μ} {b : ℤ → ℝ}
    (hb : Summable b) (h₀ : ∀ i, 0 ≤ b i)
    (ha : ∀ i, ∀ᵐ x ∂μ, ‖A i x‖ ≤ b i)
    (hf : ∀ t, ∀ᵐ x ∂μ, HasSum (fun i => character (-i) t * A i x) (f t x)) :
    Expansion f A := by
  have hs : Summable (fun i => ‖A i‖) := by
    refine (hb.mul_left (Real.sqrt (μ.real univ))).of_nonneg_of_le
      (fun _ => norm_nonneg _) ?_
    exact fun i => finite_norm (h₀ i) (ha i)
  have he (t : ℝ) : HasSum (fun i => sectionMode A i t) (f t) := by
    have hsm : ∀ᵐ x ∂μ, ∀ i, sectionMode A i t x = character (-i) t * A i x := by
      refine ae_all_iff.mpr ?_
      intro i
      exact Lp.coeFn_smul (character (-i) t) (A i)
    refine vector_sum hb h₀ ?_ ?_
    · intro i
      filter_upwards [hsm,ha i] with x hx hi
      rw [hx i,norm_mul,character_norm,one_mul]
      exact hi
    · filter_upwards [hsm,hf t] with x hx hi
      simpa only [hx] using hi
  refine ⟨?_,hs,he⟩
  have hsum : f = fun t => ∑' i, sectionMode A i t := funext fun t => (he t).tsum_eq.symm
  rw [hsum]
  refine continuous_tsum (fun i => (character_cont (-i)).smul continuous_const) hs ?_
  intro i t
  simp [sectionMode,norm_smul,character_norm]

#print axioms omitted
#print axioms finite_norm
#print axioms vector_sum
#print axioms scalar_expansion
end Helmholtz.Simple.CircularData
end
