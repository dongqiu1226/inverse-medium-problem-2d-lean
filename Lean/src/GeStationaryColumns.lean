import GeStationaryProduct

/-!
Lemma 5.7, lines 1867–1876. Classification C.
Measurability and integrability of the arclength product kernels
for bounded fields against a real L¹ test.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {μ : Space} {ν : Edge} {A B : ℝ} {U P : Probe} {g v : Scalar}
  {D : Type*} [MeasurableSpace D]

theorem BoundedProbe.slice (h : BoundedProbe P A) {x : D → Plane} {y : D → ℝ}
    (hx : Measurable x) (hy : Measurable y) : Measurable (fun p ↦ P (x p) (y p)) :=
  h.1.comp (hx.prodMk hy)

theorem BoundedProbe.column (h : BoundedProbe P A) (hv : Test μ v)
    {x : D → Plane} {s t : D → ℝ}
    (hx : Measurable x) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun p ↦ columnProduct P v (s p,t p) (x p)) :=
  ((conj_meas (h.slice hx hs)).mul
    (Complex.continuous_ofReal.measurable.comp (hv.1.comp hx))).mul (h.slice hx ht)

theorem column_estimate (h : BoundedProbe P A) (v : Scalar) (p : PairY) (x : Plane) :
    ‖columnProduct P v p x‖ ≤ |v x| * A^2 := by
  rw [columnProduct,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
  have hh := mul_le_mul (h.2 x p.1) (h.2 x p.2) (norm_nonneg _)
    ((norm_nonneg _).trans (h.2 x p.1))
  simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hh (abs_nonneg (v x))

theorem column_meas (h : BoundedProbe P A) (hv : Test μ v) (p : PairY) :
    Measurable (columnProduct P v p) :=
  h.column hv (x := id) (s := fun _ ↦ p.1) (t := fun _ ↦ p.2)
    measurable_id measurable_const measurable_const

theorem column_int (h : BoundedProbe P A) (hv : Test μ v) (p : PairY) :
    Integrable (columnProduct P v p) μ :=
  (hv.2.abs.mul_const (A^2)).mono' (column_meas h hv p).aestronglyMeasurable
    (Filter.Eventually.of_forall (column_estimate h v p))

theorem response_meas [SFinite μ] (h : BoundedProbe P A) (hv : Test μ v) :
    Measurable (response μ P v) := by
  have hh : Measurable (fun z : PairY × Plane ↦ columnProduct P v z.1 z.2) :=
    h.column hv measurable_snd (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst)
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem response_bound (h : BoundedProbe P A) (hv : Test μ v) (p : PairY) :
    ‖response μ P v p‖ ≤ (∫ x, |v x| ∂μ)*A^2 := by
  rw [response,← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (column_int h hv p).norm (hv.2.abs.mul_const _)
      (column_estimate h v p))

theorem mass_integrable [SFinite μ] [IsFiniteMeasure ν]
    (h : BoundedProbe P A) (hv : Test μ v) :
    Integrable (fun p ↦ ‖response μ P v p‖^2) (ν.prod ν) := by
  refine (integrable_const (((∫ x, |v x| ∂μ)*A^2)^2)).mono'
    ((response_meas h hv).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (response_bound h hv p) _

#print axioms BoundedProbe.slice
#print axioms BoundedProbe.column
#print axioms column_estimate
#print axioms column_meas
#print axioms column_int
#print axioms response_meas
#print axioms response_bound
#print axioms mass_integrable
end Helmholtz.Paper.Stationary
end
