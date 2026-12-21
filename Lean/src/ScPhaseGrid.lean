import ScRealPartition

/-!
Paper 4.8, lines 1231–1238. True tensor product boxes
and their enlarged Fourier cutoffs. The spatial and frequency
partitions are independent and fixed before h.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Metric


def separatedSymbol (a b : Fn) (z : Phase) := a z.1*b z.2

structure PlaneGrid (f : Fn) (ε : ℝ) (N : ℕ) where
  center : Fin N → Plane
  cell : Fin N → Fn
  sum : ∀ x, f x = ∑ i, cell i x
  smooth : ∀ i, ContDiff ℝ ∞ (cell i)
  compact : ∀ i, HasCompactSupport (cell i)
  contained : ∀ i, tsupport (cell i) ⊆ tsupport f
  range : ∀ i x, cell i x ∈ Icc (0:ℝ) 1
  base : ∀ i, center i ∈ tsupport f
  proximity : ∀ i x, x ∈ tsupport (cell i) → dist (center i) x ≤ ε

variable {ε δ r B ρ : ℝ} {f g : Fn} {N J : ℕ}

theorem plane_grid_exists (he : 0 < ε) (hc : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    ∃ n, Nonempty (PlaneGrid f ε n) := by
  obtain ⟨n,z,a,hs,ha,hz⟩ := partition_real he hc hk hb
  refine ⟨n,⟨⟨z,a,hs,fun i ↦ (ha i).1,fun i ↦ (ha i).2.1,fun i ↦ (ha i).2.2.1,
    fun i ↦ (ha i).2.2.2,fun i ↦ (hz i).1,?_⟩⟩⟩
  intro i x hx
  rw [dist_eq_norm_sub]
  exact (hz i).2 x hx

theorem box_support (a b : Fn) :
    tsupport (separatedSymbol a b) ⊆ tsupport a ×ˢ tsupport b := by
  refine closure_minimal ?_ (isClosed_closure.prod isClosed_closure)
  intro z hz
  change a z.1*b z.2 ≠ 0 at hz
  exact ⟨subset_closure (left_ne_zero_of_mul hz),subset_closure (right_ne_zero_of_mul hz)⟩

theorem box_symbol_data (X : PlaneGrid f ε N) (P : PlaneGrid g ε J)
    (i : Fin N) (j : Fin J) :
    ContDiff ℝ ∞ (separatedSymbol (X.cell i) (P.cell j)) ∧
      HasCompactSupport (separatedSymbol (X.cell i) (P.cell j)) ∧
      (∀ z, separatedSymbol (X.cell i) (P.cell j) z ∈ Icc (0:ℝ) 1) := by
  refine ⟨((X.smooth i).comp contDiff_fst).mul ((P.smooth j).comp contDiff_snd),
    ?_,?_⟩
  · have hx : IsCompact (tsupport (X.cell i)) := X.compact i
    have hp : IsCompact (tsupport (P.cell j)) := P.compact j
    exact (hx.prod hp).of_isClosed_subset isClosed_closure (box_support _ _)
  intro z
  exact ⟨mul_nonneg (X.range i _).1 (P.range j _).1,
    (mul_le_of_le_one_right (X.range i _).1 (P.range j _).2).trans (X.range i _).2⟩

theorem grid_box_sum (X : PlaneGrid f ε N) (P : PlaneGrid g ε J) (z : Phase) :
    (∑ i, ∑ j, separatedSymbol (X.cell i) (P.cell j) z) = f z.1*g z.2 := by
  rw [X.sum z.1,P.sum z.2,Finset.sum_mul]
  simp only [Finset.mul_sum,separatedSymbol]

theorem cell_diameter (X : PlaneGrid f ε N)
    {i : Fin N} {x y : Plane} (hx : x ∈ tsupport (X.cell i))
    (hy : y ∈ tsupport (X.cell i)) :
    dist x y ≤ 2*ε := by
  refine (dist_triangle x (X.center i) y).trans ?_
  rw [dist_comm x,two_mul]
  exact add_le_add (X.proximity i x hx) (X.proximity i y hy)

theorem box_narrow (X : PlaneGrid f ε N) (P : PlaneGrid g ε J)
    (hf : ∀ p ∈ tsupport g, ‖p‖ ∈ Icc r B) (he : 2*ε ≤ δ)
    (i : Fin N) (j : Fin J) :
    narrow (separatedSymbol (X.cell i) (P.cell j)) r B δ := by
  intro u hu
  have hp := (box_support _ _ hu).2
  refine ⟨hf _ (P.contained j hp),?_⟩
  intro v hv
  exact (cell_diameter P hp (box_support _ _ hv).2).trans he

#print axioms plane_grid_exists
#print axioms box_support
#print axioms box_symbol_data
#print axioms grid_box_sum
#print axioms cell_diameter
#print axioms box_narrow

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
