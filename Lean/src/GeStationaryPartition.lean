import GeStationaryKernel

/-!
Lemma 5.7, lines 1864–1876. Classification C.
The partitions on the two arclength variables are identical. Their
overlap is nonnegative and at most one, pointwise and without an
extra factor counting the number of arcs.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {ι : Type} [Fintype ι] {χ : Cuts ι}

theorem ArcSquare.cut_bound (h : ArcSquare χ) (i : ι) (y : ℝ) :
    |χ i y| ≤ 1 := by
  have h₀ : (χ i y)^2 ≤ ∑ j, (χ j y)^2 :=
    Finset.single_le_sum (f := fun j ↦ (χ j y)^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [h.2.2 y] at h₀
  rw [abs_of_nonneg (h.2.1 i y)]
  nlinarith

theorem ArcSquare.overlap_bounds (h : ArcSquare χ) (p : PairY) :
    overlap χ p ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (h.2.1 i p.1) (h.2.1 i p.2)
  have h₀ : 2*overlap χ p ≤ ∑ i, ((χ i p.1)^2+(χ i p.2)^2) := by
    rw [overlap,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (χ i p.1-χ i p.2)]
  rw [Finset.sum_add_distrib,h.2.2,h.2.2] at h₀
  linarith

theorem ArcSquare.overlap_meas (h : ArcSquare χ) : Measurable (overlap χ) :=
  Finset.measurable_sum _ fun i _ ↦ ((h.1 i).comp measurable_fst).mul
    ((h.1 i).comp measurable_snd)

theorem overlap_integral (h : ArcSquare χ) {ν : Edge} [IsFiniteMeasure ν]
    {f : ℝ → ℂ} (hf : Measurable f) (hi : Integrable f ν)
    (i : ι) : Integrable (fun s ↦ (χ i s:ℂ)*f s) ν := by
  refine hi.norm.mono' (((Complex.continuous_ofReal.measurable.comp (h.1 i)).mul hf).aestronglyMeasurable) ?_
  filter_upwards with s
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.cut_bound i s)

#print axioms ArcSquare.cut_bound
#print axioms ArcSquare.overlap_bounds
#print axioms ArcSquare.overlap_meas
#print axioms overlap_integral
end Helmholtz.Paper.Stationary
end
