import HourDCuts
import WFA2Period
import ScFieldDefect

/-!
The actual arclength space admits a countably infinite Hilbert basis.
Weak continuity of the tested total solution gives measurability of the
row by expansion in that basis. In particular the pointwise chosen rows
of an L² angular kernel require no independent measurability hypothesis.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows (anglesOf RowFamily Total totalSolution)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (circleBasis angle_value)
namespace Helmholtz.HourD

theorem mode_sum (s : Finset ℤ) (x : CircleL2) :
    (∑ j ∈ s, ‖inner ℂ x (mode j)‖^2) ≤ (2*π)*‖x‖^2 := by
  have hp : 0 < 2*π := by positivity
  have hb := pow_le_pow_left₀ (norm_nonneg _) (projection_le s x) 2
  rw [finite_energy] at hb
  apply le_of_mul_le_mul_left _ hp
  have he (j : ℤ) : ‖inner ℂ x (mode j)‖^2 = (2*π)^2*‖coefficient x j‖^2 := by
    rw [coefficient,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,
      norm_inner_symm,div_pow]
    field_simp
  simp_rw [he]
  rw [← Finset.mul_sum]
  calc
    _ = (2*π)^2*((2*π)*∑ j ∈ s, ‖coefficient x j‖^2) := by ring
    _ ≤ (2*π)^2*‖x‖^2 := mul_le_mul_of_nonneg_left hb (sq_nonneg (2*π))
    _ = _ := by ring

theorem circle_infinite {ι : Type*} (e : HilbertBasis ι ℂ CircleL2) : Infinite ι := by
  classical
  refine ⟨?_⟩
  intro h
  letI : Fintype ι := Fintype.ofFinite _
  let s := (Finset.range (Fintype.card ι + 1)).image (fun j : ℕ => (j : ℤ))
  have hs : s.card = Fintype.card ι + 1 := by
    unfold s
    rw [Finset.card_image_of_injective _ (by intro i j hij; exact Int.ofNat_inj.mp hij),
      Finset.card_range]
  have he (j : ℤ) : ∑ i, ‖inner ℂ (e i) (mode j)‖^2 = 2*π := by
    have hsum := (WFA2.basis_square e (mode j)).tsum_eq
    rw [tsum_fintype] at hsum
    rw [hsum]
    apply Complex.ofReal_injective
    simpa [inner_self_eq_norm_sq_to_K] using mode_pair j j
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mode_sum s (e i))
  rw [Finset.sum_comm] at hb
  simp only [he,e.orthonormal.1,one_pow,mul_one,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hs,Nat.cast_add,Nat.cast_one] at hb
  linarith [Real.pi_pos]

theorem circle_basis : ∃ e : ℕ → CircleL2, circleBasis e := by
  classical
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : IsFiniteMeasure ν := Direct.Comparison.finite_arc
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ CircleL2
  letI := WFA2.countable_coordinates b
  letI := circle_infinite b
  letI := Classical.choice (nonempty_denumerable w)
  let σ := (Denumerable.eqv w).symm
  refine ⟨fun i => b (σ i),fun g => σ.hasSum_iff.mpr (WFA2.basis_square b g),?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    simp [inner_self_eq_norm_sq_to_K,b.orthonormal.1]
  rw [if_neg h]
  exact b.orthonormal.inner_eq_zero (fun hij => h (σ.injective hij))

theorem row_measurable {n : Medium} {k : ℝ} {U : Total} {r : RowFamily}
    (ht : totalSolution n k U) (hr : ∀ x, anglesOf U r x) :
    AEStronglyMeasurable r volume := by
  classical
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : IsFiniteMeasure ν := Direct.Comparison.finite_arc
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ CircleL2
  letI := WFA2.countable_coordinates b
  have hc (i : w) : Continuous (fun x => inner ℂ (b i) (r x)) := by
    have he (x : Plane) : inner ℂ (b i) (r x) =
        conj (((2*π:ℝ):ℂ)*synthesisValue U (b i) x) := by
      rw [← angle_value (hr x),inner_conj_symm]
    simp_rw [he]
    exact Complex.continuous_conj.comp (continuous_const.mul (ht (b i)).1)
  let f (s : Finset w) (x : Plane) := ∑ i ∈ s, inner ℂ (b i) (r x) • b i
  have hf (s : Finset w) : Continuous (f s) :=
    continuous_finsetSum _ (fun i _ => (hc i).smul continuous_const)
  apply aestronglyMeasurable_of_tendsto_ae atTop (f := f)
    (fun s => (hf s).aestronglyMeasurable)
  filter_upwards with x
  have h := b.hasSum_repr (r x)
  simp only [HilbertBasis.repr_apply_apply] at h
  exact h

#print axioms circle_basis
#print axioms row_measurable
end Helmholtz.HourD
end
