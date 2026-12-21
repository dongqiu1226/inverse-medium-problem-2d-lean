import GeStationaryColumns

/-!
Lemma 5.7, lines 1867–1875. Classification C.
Absolute integrability on the product of both interior points with
both arclength variables, before any change of order of integration.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {ι : Type} [Fintype ι] {χ : Cuts ι}
  {μ : Space} {ν : Edge} {A B : ℝ} {U P : Probe} {g v : Scalar}

def product (χ : Cuts ι) (U P : Probe) (g v : Scalar) (z : PairX × PairY) :=
  (overlap χ z.2:ℂ) * (conj (columnProduct U g z.2 z.1.1) * columnProduct P v z.2 z.1.2)

def angularPair (μ : Space) (χ : Cuts ι) (U P : Probe) (g v : Scalar) (p : PairY) :=
  overlap χ p * (conj (response μ U g p) * response μ P v p).re

theorem product_meas (hχ : ArcSquare χ)
    (hU : BoundedProbe U A) (hP : BoundedProbe P B) (hg : Test μ g) (hv : Test μ v) :
    Measurable (product χ U P g v) := by
  have h₀ : Measurable (fun z : PairX × PairY ↦ columnProduct U g z.2 z.1.1) :=
    hU.column hg (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have h₁ : Measurable (fun z : PairX × PairY ↦ columnProduct P v z.2 z.1.2) :=
    hP.column hv (measurable_snd.comp measurable_fst)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  exact (Complex.continuous_ofReal.measurable.comp (hχ.overlap_meas.comp measurable_snd)).mul
    ((conj_meas h₀).mul h₁)

theorem product_integrable [SFinite μ] [IsFiniteMeasure ν] (hχ : ArcSquare χ)
    (hU : BoundedProbe U A) (hP : BoundedProbe P B) (hg : Test μ g) (hv : Test μ v) :
    Integrable (product χ U P g v) ((μ.prod μ).prod (ν.prod ν)) := by
  have hs : Measurable (fun q : PairX ↦ |g q.1| * |v q.2|) :=
    (hg.1.abs.comp measurable_fst).mul (hv.1.abs.comp measurable_snd)
  have hi := prod_integrable hg.1.abs hv.1.abs hg.2.abs hv.2.abs
  have hj : Integrable (fun _ : PairY ↦ A^2*B^2) (ν.prod ν) := integrable_const _
  refine (prod_integrable hs measurable_const hi hj).mono'
    (product_meas hχ hU hP hg hv).aestronglyMeasurable ?_
  filter_upwards with z
  rw [product,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hχ.overlap_bounds z.2).1]
  apply (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (hχ.overlap_bounds z.2).2).trans
  refine (mul_le_mul (column_estimate hU g z.2 z.1.1)
    (column_estimate hP v z.2 z.1.2) (norm_nonneg _)
    (mul_nonneg (abs_nonneg _) (sq_nonneg _))).trans_eq ?_
  ring

theorem interior_integral (χ : Cuts ι) [SFinite μ]
    (hU : BoundedProbe U A) (hP : BoundedProbe P B) (hg : Test μ g) (hv : Test μ v)
    (p : PairY) :
    (∫ q, product χ U P g v (q,p) ∂μ.prod μ).re = angularPair μ χ U P g v p := by
  have hu := column_meas hU hg p
  unfold product angularPair response
  dsimp only
  rw [integral_const_mul,separated_integral (conj_meas hu) (column_meas hP hv p)
    (conj_int hu (column_int hU hg p)) (column_int hP hv p),integral_conjugate,
    Complex.re_ofReal_mul]

#print axioms product_meas
#print axioms product_integrable
#print axioms interior_integral
end Helmholtz.Paper.Stationary
end
