import Mathlib

/-!
Proposition 3.3, lines 706–712. Work with the full continuous interval,
not discrete measured frequencies. One closed cell is selected in each
pair of consecutive subintervals. The separation includes both endpoints.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
namespace Helmholtz.Direct.Interpolation


def width (α K : ℝ) (N : ℕ) := (K-α*K)/(2*((N:ℝ)+1))
def start (α K : ℝ) (N j : ℕ) := α*K+2*(j:ℝ)*width α K N
def stop (α K : ℝ) (N j : ℕ) := start α K N j+width α K N
def cell (α K : ℝ) (N j : ℕ) := Icc (start α K N j) (stop α K N j)

def mean (e : ℝ → ℝ) (α K : ℝ) :=
  (∫ k in Icc (α*K) K, e k)/(K-α*K)

variable {α K : ℝ} {N i j : ℕ}

theorem band_length (hα : α < 1) (hK : 0 < K) : 0 < K-α*K :=
  sub_pos.mpr (mul_lt_of_lt_one_left hK hα)

theorem width_pos (hα : α < 1) (hK : 0 < K) (N : ℕ) : 0 < width α K N :=
  div_pos (band_length hα hK) (by positivity)

theorem width_eq (hα : α < 1) (hK : 0 < K) (N : ℕ) :
    2*((N:ℝ)+1)*width α K N = K-α*K := by
  have h := band_length hα hK
  unfold width
  field_simp

theorem start_le (hα : α < 1) (hK : 0 < K) (N j : ℕ) :
    start α K N j ≤ stop α K N j :=
  le_add_of_nonneg_right (width_pos hα hK _).le

theorem cell_in (hα : α < 1) (hK : 0 < K) (hj : j ≤ N) :
    cell α K N j ⊆ Icc (α*K) K := by
  have hp := width_pos hα hK N
  have he := width_eq hα hK N
  have h₀ := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ N by exact_mod_cast hj) hp.le
  apply Icc_subset_Icc
  · exact le_add_of_nonneg_right (by positivity)
  · unfold stop start
    linarith

def apart (i j : ℕ) := i-j+(j-i)

theorem apart_symm (i j : ℕ) : apart i j = apart j i := by
  unfold apart
  omega

theorem apart_right (h : i ≤ j) : apart i j = j-i := by
  unfold apart
  omega

theorem gap_right (hα : α < 1) (hK : 0 < K) (hij : i < j)
    {x y : ℝ} (hx : x ∈ cell α K N i) (hy : y ∈ cell α K N j) :
    width α K N * (apart i j:ℝ) ≤ y-x := by
  have hp := width_pos hα hK N
  have ht := mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ j by exact_mod_cast hij) hp.le
  rw [apart_right hij.le,Nat.cast_sub hij.le]
  have h₁ := hx.2
  have h₂ := hy.1
  unfold stop start at h₁
  unfold start at h₂
  linarith only [h₁,h₂,ht]

theorem gap (hα : α < 1) (hK : 0 < K) (hij : i ≠ j)
    {x y : ℝ} (hx : x ∈ cell α K N i) (hy : y ∈ cell α K N j) :
    width α K N * (apart i j:ℝ) ≤ |x-y| := by
  rcases lt_or_gt_of_ne hij with h|h
  · rw [abs_sub_comm]
    exact (gap_right hα hK h hx hy).trans (le_abs_self _)
  · rw [apart_symm]
    exact (gap_right hα hK h hy hx).trans (le_abs_self _)

#print axioms band_length
#print axioms width_pos
#print axioms width_eq
#print axioms start_le
#print axioms cell_in
#print axioms apart_symm
#print axioms apart_right
#print axioms gap_right
#print axioms gap

end Helmholtz.Direct.Interpolation
end
