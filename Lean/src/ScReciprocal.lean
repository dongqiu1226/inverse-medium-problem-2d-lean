import ScAxialBounds

/-!
Lemma 4.2, line 828. Expand the actual conjugating
coefficient b=m^(-1/2). Only positivity and reciprocal
bounds are used, with one h-dependent loss in b''.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def rootReciprocal (m : Plane → ℝ) (x : Plane) := (Real.sqrt (m x))⁻¹
def principalCoeff (m : Plane → ℝ) (x : Plane) := (m x)⁻¹
def conjugatePotential (m : Plane → ℝ) (x : Plane) :=
  rootReciprocal m x * ∑ i : Coord, secondAlong (rootReciprocal m) i i x

variable {m : Plane → ℝ} {C B F : ℝ}

theorem reciprocal_smooth (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x) :
    ContDiff ℝ ∞ (rootReciprocal m) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact ((Real.contDiffAt_sqrt (hp x).ne').comp x hm.contDiffAt).inv
    (Real.sqrt_pos.mpr (hp x)).ne'

theorem reciprocal_square (hp : ∀ x, 0 < m x) :
    principalCoeff m = fun x ↦ rootReciprocal m x * rootReciprocal m x := by
  funext x
  rw [principalCoeff,rootReciprocal,← sq,inv_pow,Real.sq_sqrt (hp x).le]

theorem reciprocal_first (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x)
    (i : Coord) (x : Plane) :
    firstAlong (rootReciprocal m) i x =
      -(firstAlong m i x)*(rootReciprocal m x)^3/2 := by
  have hd := axis_has_deriv hm x i
  have hn : m (x+(0:ℝ) • axis i) ≠ 0 := by simpa using (hp x).ne'
  have hr : Real.sqrt (m (x+(0:ℝ) • axis i)) ≠ 0 := by
    simpa using (Real.sqrt_pos.mpr (hp x)).ne'
  have he := (axis_has_deriv (reciprocal_smooth hm hp) x i).unique ((hd.sqrt hn).inv hr)
  rw [he]
  simp only [zero_smul,add_zero,rootReciprocal]
  field_simp [(Real.sqrt_pos.mpr (hp x)).ne'] <;> ring

theorem reciprocal_second (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x)
    (i j : Coord) (x : Plane) :
    secondAlong (rootReciprocal m) i j x =
      (-(secondAlong m i j x)*(rootReciprocal m x)^3 -
        3*firstAlong m i x*(rootReciprocal m x)^2*firstAlong (rootReciprocal m) j x)/2 := by
  have h₀ := reciprocal_smooth hm hp
  have h₁ := (axis_has_deriv (axial_step hm i) x j).neg
  have h₂ := (axis_has_deriv h₀ x j).pow 3
  have h₃ := (h₁.mul h₂).div_const 2
  have h₄ := axis_has_deriv (axial_step h₀ i) x j
  have he : firstAlong (rootReciprocal m) i = fun z ↦
      -(firstAlong m i z)*(rootReciprocal m z)^3/2 := funext (reciprocal_first hm hp i)
  change HasDerivAt (fun t : ℝ ↦ firstAlong (rootReciprocal m) i (x+t • axis j))
    (secondAlong (rootReciprocal m) i j x) 0 at h₄
  rw [he] at h₄
  have hx := h₄.unique h₃
  rw [hx]
  simp only [zero_smul,add_zero,secondAlong]
  norm_num <;> ring

def rootSize (B C : ℝ) := B + C*B^3 + (C*B^3+3*C*B^2*(C*B^3))

theorem reciprocal_bounds (hm : Axial m C F) (hp : ∀ x, 0 < m x)
    (hb : 0 < B) (hc : 0 < C) (hf : 1 ≤ F)
    (hi : ∀ x, (m x)⁻¹ ≤ B^2) :
    Axial (rootReciprocal m) (rootSize B C) F := by
  have hF : 0 < F := zero_lt_one.trans_le hf
  have h₁ (x : Plane) : |rootReciprocal m x| ≤ B := by
    apply le_of_sq_le_sq _ hb.le
    rw [sq_abs,sq,← congrFun (reciprocal_square hp) x]
    exact hi x
  have h₂ (i : Coord) (x : Plane) : |firstAlong (rootReciprocal m) i x| ≤ C*B^3 := by
    rw [reciprocal_first hm.smooth hp,abs_div,abs_mul,abs_neg,abs_pow,abs_of_pos
      (by norm_num : (0:ℝ) < 2)]
    have he := mul_le_mul (hm.first i x)
      (pow_le_pow_left₀ (abs_nonneg _) (h₁ x) 3) (by positivity) hc.le
    linarith [show 0 ≤ C*B^3 by positivity]
  have h₃ : C*B^3+3*C*B^2*(C*B^3) ≤ rootSize B C := by
    unfold rootSize
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨reciprocal_smooth hm.smooth hp,fun x ↦ (h₁ x).trans ?_,
    fun i x ↦ (h₂ i x).trans ?_,?_⟩
  · unfold rootSize
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  · exact (le_add_of_nonneg_right (by positivity)).trans h₃
  intro i j x
  rw [reciprocal_second hm.smooth hp,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_neg,abs_pow,abs_mul,abs_mul,abs_mul,abs_pow,
    abs_of_pos (by norm_num : (0:ℝ)<3)]
  have he := mul_le_mul (hm.second i j x)
    (pow_le_pow_left₀ (abs_nonneg _) (h₁ x) 3) (by positivity) (by positivity)
  have ht : 3*|firstAlong m i x| * |rootReciprocal m x|^2*
      |firstAlong (rootReciprocal m) j x| ≤ 3*C*B^2*(C*B^3) := by
    gcongr
    · exact hm.first i x
    · exact h₁ x
    exact h₂ j x
  refine (add_le_add he (ht.trans (le_mul_of_one_le_right (by positivity) hf))).trans ?_
  exact (show C*F*B^3+3*C*B^2*(C*B^3)*F = (C*B^3+3*C*B^2*(C*B^3))*F
    by ring).le.trans (mul_le_mul_of_nonneg_right h₃ hF.le)

#print axioms reciprocal_smooth
#print axioms reciprocal_square
#print axioms reciprocal_first
#print axioms reciprocal_second
#print axioms reciprocal_bounds

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
