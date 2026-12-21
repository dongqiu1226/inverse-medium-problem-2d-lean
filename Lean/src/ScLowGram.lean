import ScDefectMultipliers

/-!
Lemma 4.7, lines 1158–1163. Exact angular integration
of the low-low correction, first at two fixed joining points.
Conjugation is on the one-sided propagator.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def lowProduct (h E χ : ℝ) (m n q : Medium) (K : SpatialKernel)
    (A B : CircleL2) (s t : RowFamily) (v : Signal) :=
  (E:ℂ)*(h:ℂ)^2*(χ:ℂ)^2 * ∫ y : Plane,
    v y / ((Real.sqrt (m y*n y):ℝ):ℂ) * densityPair h B (weighted n t y) *
      ∫ z : Plane, densityPair h A (weighted m s z) *
        ((q z / m z:ℝ):ℂ)*conj (K y z)

variable {h E χ L D C : ℝ} {K : SpatialKernel} {m n q : Medium}
variable {s t : RowFamily} {v : Signal}

theorem density_weight (h : ℝ) (A : CircleL2) (m : Medium)
    (s : RowFamily) (x : Plane) :
    densityPair h A (weighted m s x) =
      (Real.sqrt (m x):ℂ) * gram A (s x) / ((4*Real.pi*h^2:ℝ):ℂ) := by
  unfold densityPair weighted gram
  erw [← Complex.coe_smul,inner_smul_right]
  ring

theorem sqrt_identity {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x:ℂ)^2 = (x:ℂ) := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt hx.le]

theorem low_scale_identity (hh : 0 < h) (hm : ∀ x, 0 < m x) (hn : ∀ x, 0 < n x)
    (s t : RowFamily) (K : SpatialKernel) (q : Medium) (A B : CircleL2)
    (x y : Plane) (E χ : ℝ) (c : ℂ) :
    ((gramScale h:ℂ)⁻¹) * ((χ:ℂ)^2*c *
        (conj (lowKernel E m q K x y) * gram A (s y) * gram B (t x))) =
    (E:ℂ)*(h:ℂ)^2*(χ:ℂ)^2 *
      (c / ((Real.sqrt (m x*n x):ℝ):ℂ) * densityPair h B (weighted n t x) *
        (densityPair h A (weighted m s y) * ((q y/m y:ℝ):ℂ)*conj (K x y))) := by
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ht : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hx : (Real.sqrt (m x):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hm x)).ne'
  have hy : (Real.sqrt (m y):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hm y)).ne'
  have hz : (Real.sqrt (n x):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hn x)).ne'
  rw [density_weight,density_weight,Real.sqrt_mul (hm x).le]
  unfold gramScale lowKernel
  simp only [map_mul,Complex.conj_ofReal]
  push_cast
  rw [← sqrt_identity (hm y)]
  field_simp [hp,ht,hx,hy,hz] <;> ring


theorem transport_gram (hk : Continuous (Function.uncurry K))
    (hb : ∀ x y, ‖K x y‖ ≤ D) (hs : Integrable s) (x : Plane) (g : CircleL2) :
    gram g (transportRow K s x) =
      ∫ y : Plane, conj (K x y)*gram g (s y) := by
  rw [gram,transported_inner hk hb hs x g,← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  unfold gram
  ring

theorem low_point (hh : 0 < h) (hm : ∀ x, 0 < m x) (hn : ∀ x, 0 < n x)
    (hs : rowControl (diskRow L s) C) (t : RowFamily)
    (hk : Continuous (Function.uncurry (lowKernel E m q K)))
    (hb : ∀ x y, ‖lowKernel E m q K x y‖ ≤ D)
    (hq : ∀ x, L < ‖x‖ → q x = 0)
    (A B : CircleL2) (χ : ℝ) {x : Plane} (hx : ‖x‖ ≤ L) (c : ℂ) :
    (gramScale h:ℂ)⁻¹ * ((χ:ℂ)^2*c *
        (gram A (lowRow L E m q K s x) * gram B (diskRow L t x))) =
    (E:ℂ)*(h:ℂ)^2*(χ:ℂ)^2 *
      (c / ((Real.sqrt (m x*n x):ℝ):ℂ) * densityPair h B (weighted n t x) *
        ∫ y : Plane, densityPair h A (weighted m s y) *
          ((q y / m y:ℝ):ℂ)*conj (K x y)) := by
  rw [lowRow,disk_eval hx,disk_eval hx,transport_gram hk hb (disk_row_l1 hs),
    ← integral_mul_const,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : ‖y‖ ≤ L
  · rw [disk_eval hy]
    exact low_scale_identity hh hm hn s t K q A B x y E χ c
  simp [lowKernel,hq y (lt_of_not_ge hy)]

#print axioms density_weight
#print axioms sqrt_identity
#print axioms low_scale_identity
#print axioms transport_gram
#print axioms low_point

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
