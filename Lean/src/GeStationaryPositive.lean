import GeStationaryCauchy

/-!
Lemma 5.7, lines 1864–1876. Classification C.
The mixed bound is for the same k, ν, χ and actual fields. The second
factor is the square root of the quadratic form with the test
probe on both sides.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {ι : Type} [Fintype ι] {χ : Cuts ι}
  {μ : Space} {ν : Edge} [SFinite μ] [IsFiniteMeasure ν]
  {k A B : ℝ} {U P : Probe} {g v : Scalar}

theorem diagonal_control (hχ : ArcSquare χ) (hk : 0 ≤ k)
    (hP : BoundedProbe P B) (hv : Test μ v) :
    pairing μ (kernel ν P P χ k) v v ∈ Icc (0:ℝ) (Z μ ν P k v ^ 2) := by
  obtain ⟨_,hi,he⟩ := quadratic_identity (ν := ν) hχ hP hP hv hv k
  rw [he,Z_sq hk,mass,← integral_const_mul]
  constructor
  · apply integral_nonneg
    intro p
    rw [angular_diag]
    exact mul_nonneg hk (mul_nonneg (hχ.overlap_bounds p).1 (sq_nonneg _))
  refine integral_mono hi ((mass_integrable hP hv).const_mul _) ?_
  intro p
  rw [angular_diag]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sq_nonneg _) (hχ.overlap_bounds p).2) hk

theorem positive (hχ : ArcSquare χ) (hk : 0 ≤ k)
    (hU : BoundedProbe U A) (hP : BoundedProbe P B)
    (hg : Test μ g) (hv : Test μ v) :
    |pairing μ (kernel ν U P χ k) g v| ≤
      Z μ ν P k v * Real.sqrt (pairing μ (kernel ν U U χ k) g g) := by
  have hh := (diagonal_control (ν := ν) hχ hk hU hg).1
  have he := (quadratic_bound (ν := ν) hχ hk hU hP hg hv).trans
    (mul_le_mul_of_nonneg_left (diagonal_control (ν := ν) hχ hk hP hv).2 hh)
  have hp : 0 ≤ Z μ ν P k v := by unfold Z; positivity
  apply le_of_sq_le_sq _ (mul_nonneg hp (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt hh,mul_comm]
  exact he

#print axioms diagonal_control
#print axioms positive
end Helmholtz.Paper.Stationary
end
