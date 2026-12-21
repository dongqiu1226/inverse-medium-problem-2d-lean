import ScUniformGram

/-!
Lemmas 4.3 and 4.6, lines 909–914 and 1071.
A positive compact neighborhood J of the support of χ can
be restricted to I₀. The complementary estimate is used on
both sides of the energy interval, including E ≤ 0.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


variable {a b h A B M : ℝ} {χ «ω» : ℝ → ℝ} {R U : ResolvingRows} {W : Kernel}

/-- The compact on-window error is required only on J.
The order chosen for the complement can be nonintegral. -/
theorem density_window {J : Set ℝ} (hj : J ⊆ Icc (a^2) (b^2))
    (hχ : tsupport χ ⊆ J) (hh : 0 < h) (hu : h ≤ 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hin : ∀ E ∈ J, ∀ x y, ‖(χ E:ℂ)*densityPair h (R E x) (U E y) -
      timeKernel h «ω» W E x y‖ ≤ A*h^(M+1))
    (hout : ∀ E ∉ J, ∀ x y, ‖timeKernel h «ω» W E x y‖ ≤
      B*h^(M+2)*(1+|E|)^(-(M+2))) :
    windowLoss a b h M (A+B) χ «ω» R U W := by
  have hbp : B*h^(M+2) ≤ (A+B)*h^(M+1) := by
    exact mul_le_mul (le_add_of_nonneg_left ha)
      (Real.rpow_le_rpow_of_exponent_ge hh hu (by linarith)) (by positivity) (by positivity)
  constructor
  · intro E _ x y
    by_cases hE : E ∈ J
    · exact (hin E hE x y).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (by positivity))
    have hz : χ E = 0 := by
      by_contra h
      exact hE (hχ (subset_closure (show E ∈ Function.support χ from h)))
    rw [hz,Complex.ofReal_zero,zero_mul,zero_sub,norm_neg]
    have hl : (1+|E|)^(-(M+2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg _))
        (by linarith)
    exact (hout E hE x y).trans ((mul_le_of_le_one_right (by positivity) hl).trans hbp)
  intro E hE x y
  refine (hout E (fun he ↦ hE (hj he)) x y).trans ?_
  exact mul_le_mul hbp (Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right (abs_nonneg _)) (by linarith)) (by positivity) (by positivity)

theorem mask_support {S : Set Plane} {κ : SpatialKernel} {f : Phase → ℝ}
    (hs : ∀ z ∈ tsupport f, z.1 ∈ S) {m : Plane → ℝ} {u : ResolvingRows}
    (E : ℝ) :
    ∀ x ∉ S, maskRow h κ (spatialPatch f) m u E x = 0 :=
  fun _ hx ↦ mask_outside h κ hs m u hx E

theorem cutoff_gram_support {S : Set Plane} {κ : SpatialKernel} {f : Phase → ℝ}
    (hs : ∀ z ∈ tsupport f, z.1 ∈ S) {m : Plane → ℝ} {u : ResolvingRows}
    (E : ℝ) :
    let r := maskRow h κ (spatialPatch f) m u E
    supportedPair S (fun x y ↦ densityPair h (r x) (r y)) := by
  intro r x y hxy
  have hz (x : Plane) (hx : x ∉ S) : r x = 0 := mask_outside h κ hs m u hx E
  rcases hxy with h | h
  · simp [densityPair,gram,hz x h]
  · simp [densityPair,gram,hz y h]

#print axioms density_window
#print axioms mask_support
#print axioms cutoff_gram_support

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
