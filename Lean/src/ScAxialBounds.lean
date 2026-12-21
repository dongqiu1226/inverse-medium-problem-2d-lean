import ScCommExpansion
import ScScaledDerivatives

/-!
Lemma 4.2, line 828. The only loss from a second
derivative is h^(-39/40). The first derivative remains
uniformly bounded, as required by the transport symbol.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def roughLoss (h : ℝ) := h^(-(39/40:ℝ))
def firstAlong (m : Plane → ℝ) (i : Coord) := fun x ↦ coefficientSlope m x i
def secondAlong (m : Plane → ℝ) (i j : Coord) := firstAlong (firstAlong m i) j

structure Axial (m : Plane → ℝ) (C F : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ m
  val : ∀ x, |m x| ≤ C
  first : ∀ i x, |firstAlong m i x| ≤ C
  second : ∀ i j x, |secondAlong m i j x| ≤ C*F

variable {m : Plane → ℝ} {h C F : ℝ}

theorem rough_lower (hh : 0 < h) (hu : h ≤ 1) : 1 ≤ roughLoss h := by
  simpa only [roughLoss,Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge
    hh hu (by norm_num : -(39/40:ℝ) ≤ 0)

theorem gain_identity (hh : 0 < h) : h*roughLoss h = micro h := by
  calc
    _ = h^(1:ℝ)*h^(-(39/40:ℝ)) := by rw [Real.rpow_one]; rfl
    _ = _ := by rw [← Real.rpow_add hh]; unfold micro; norm_num

theorem axial_from_smoothing (C : ℝ) (L : Plane → List Plane → ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ h : ℝ, 0 < h → ∀ m : Plane → ℝ,
      ContDiff ℝ ∞ m → FirstBound m C →
      (∀ v vs x, |along (step m v) vs x| ≤
        L v vs * h ^ (-(39/40:ℝ)*(vs.length:ℝ))) → Axial m A (roughLoss h) := by
  let B := fun i j : Coord ↦ |L (axis i) [axis j]|
  have hb (i j : Coord) : 0 ≤ B i j := abs_nonneg _
  let A := |C| + 1 + ∑ i, ∑ j, B i j
  have hn (i : Coord) : 0 ≤ ∑ j, B i j := Finset.sum_nonneg fun _ _ ↦ hb _ _
  have hn' : 0 ≤ ∑ i, ∑ j, B i j := Finset.sum_nonneg fun _ _ ↦ hn _
  have h₁ : 1 ≤ A := by unfold A; linarith [abs_nonneg C]
  have h₂ : C ≤ A := by unfold A; linarith [le_abs_self C]
  refine ⟨A,h₁,?_⟩
  intro h hh m hm hc hd
  refine ⟨hm,fun x ↦ (hc.bound x).trans h₂,?_,?_⟩
  · intro i x
    have he := (fderiv ℝ m x).le_opNorm (axis i)
    rw [Real.norm_eq_abs,unit_axis,mul_one] at he
    exact he.trans ((hc.grad x).trans h₂)
  intro i j x
  have hu := hd (axis i) [axis j] x
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one,mul_one] at hu
  have hs : B i j ≤ ∑ i, ∑ j, B i j :=
    (Finset.single_le_sum (f := B i) (fun k _ ↦ hb i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k ↦ ∑ l, B k l) (fun k _ ↦ hn k) (Finset.mem_univ i))
  have he : L (axis i) [axis j] ≤ A := (le_abs_self _).trans
    (hs.trans (le_add_of_nonneg_left (by positivity)))
  exact hu.trans (mul_le_mul_of_nonneg_right he (by unfold roughLoss; positivity : 0 ≤ roughLoss h))

theorem axial_step (hm : ContDiff ℝ ∞ m) (i : Coord) :
    ContDiff ℝ ∞ (firstAlong m i) := step_smooth hm (axis i)

theorem axis_has_deriv (hm : ContDiff ℝ ∞ m) (x : Plane) (i : Coord) :
    HasDerivAt (fun t : ℝ ↦ m (x+t • axis i)) (firstAlong m i x) 0 := by
  have hp : HasDerivAt (fun t : ℝ ↦ x+t • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
  simpa only [zero_smul,add_zero] using!
    ((hm.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hp

theorem first_product {n : Plane → ℝ} (hm : ContDiff ℝ ∞ m)
    (hn : ContDiff ℝ ∞ n) (i : Coord) (x : Plane) :
    firstAlong (fun y ↦ m y*n y) i x =
      firstAlong m i x * n x + m x * firstAlong n i x := by
  have he := (axis_has_deriv (hm.mul hn) x i).unique
    ((axis_has_deriv hm x i).mul (axis_has_deriv hn x i))
  simpa only [zero_smul,add_zero] using he

#print axioms rough_lower
#print axioms gain_identity
#print axioms axial_from_smoothing
#print axioms axial_step
#print axioms axis_has_deriv
#print axioms first_product

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
