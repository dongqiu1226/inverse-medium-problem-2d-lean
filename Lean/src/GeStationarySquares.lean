import GeStationaryFubini

/-!
Lemma 5.7, lines 1866–1875. Classification C.
Expansion of the same localized integral on both boundary factors.
The test and datum are real, while the fields are complex.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {ι : Type} [Fintype ι] {χ : Cuts ι} {ν : Edge} [IsFiniteMeasure ν]
  {A B : ℝ} {U P : Probe}

def localization (U P : Probe) (χ : Cuts ι) (i : ι) (q : PairX) (t : ℝ) :=
  (χ i t:ℂ)*link U P q t

theorem link_meas (hU : BoundedProbe U A) (hP : BoundedProbe P B) (q : PairX) :
    Measurable (link U P q) :=
  (hU.slice (x := fun _ ↦ q.1) measurable_const measurable_id).mul
    (conj_meas (hP.slice (x := fun _ ↦ q.2) measurable_const measurable_id))

theorem link_bound (hU : BoundedProbe U A) (hP : BoundedProbe P B)
    (q : PairX) (s : ℝ) : ‖link U P q s‖ ≤ A*B := by
  rw [link,norm_mul,Complex.norm_conj]
  exact mul_le_mul (hU.2 _ _) (hP.2 _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (hU.2 q.1 s))

theorem localized_integrable (hχ : ArcSquare χ) (hU : BoundedProbe U A)
    (hP : BoundedProbe P B) (q : PairX) (i : ι) :
    Measurable (localization U P χ i q) ∧ Integrable (localization U P χ i q) ν := by
  have hm := link_meas hU hP q
  have hi : Integrable (link U P q) ν := (integrable_const (A*B)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall (link_bound hU hP q))
  exact ⟨(Complex.continuous_ofReal.measurable.comp (hχ.1 i)).mul hm,
    overlap_integral hχ hm hi i⟩

theorem expand_product (χ : Cuts ι) (U P : Probe) (g v : Scalar)
    (q : PairX) (p : PairY) :
    product χ U P g v (q,p) = ((g q.1*v q.2 : ℝ):ℂ) *
      ∑ i, localization U P χ i q p.1 * conj (localization U P χ i q p.2) := by
  simp only [product,overlap,Complex.ofReal_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [localization,link,columnProduct]
  <;> ring

theorem boundary_integral (hχ : ArcSquare χ) (hU : BoundedProbe U A)
    (hP : BoundedProbe P B) (g v : Scalar) (q : PairX) :
    (∫ p, product χ U P g v (q,p) ∂ν.prod ν).re =
      formIntegrand (kernel ν U P χ 1) g v q := by
  let H := localization U P χ
  have hi (i : ι) := localized_integrable (ν := ν) hχ hU hP q i
  have hp (i : ι) :
      Integrable (fun p : PairY ↦ H i q p.1 * conj (H i q p.2)) (ν.prod ν) :=
    prod_integrable (hi i).1 (conj_meas (hi i).1) (hi i).2
      (conj_int (hi i).1 (hi i).2)
  simp_rw [expand_product]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ hp i),Complex.re_ofReal_mul,
    Complex.re_sum,formIntegrand,kernel,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_square_integral (hi i).1 (hi i).2,Complex.ofReal_re]
  rfl

#print axioms link_meas
#print axioms link_bound
#print axioms localized_integrable
#print axioms expand_product
#print axioms boundary_integral
end Helmholtz.Paper.Stationary
end
