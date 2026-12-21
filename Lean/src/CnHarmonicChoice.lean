import CnHarmonicTest

/-!
Use a single orthonormal identification of the actual plane with ℂ.
The product is the original Fourier phase at the original frequency
vector, regardless of the orientation chosen for that identification.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)

open Helmholtz.Concentration (basisVec)
open Helmholtz.WaveWindow.FirstWave.PlanarTests (line_deriv dir_off integral_direction_zero disk_integrable)
open Helmholtz.WaveWindow.FirstWave.CommonDisk
  (Exponent plane plane_cont plane_deriv coord first second pair_square pair_norm)


open Helmholtz.Nontrapping Helmholtz.Continuation.Original.Sobolev in
theorem coord_length (x : Helmholtz.Direct.Cut.Plane) : ‖coord x‖ = ‖x‖ :=
  chart.norm_map x

open Helmholtz.Nontrapping Helmholtz.Continuation.Original.Sobolev in
theorem coord_inner (x y : Helmholtz.Direct.Cut.Plane) :
    inner ℝ (coord x) (coord y) = inner ℝ x y :=
  chart.inner_map_map _ _

theorem basis_identification (i : Fin 2) :
    basisVec i = Helmholtz.WaveWindow.FirstWave.PlanarTests.axis i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [basisVec,Helmholtz.WaveWindow.FirstWave.PlanarTests.axis]

def harmonicLeft (ξ : Plane) := plane (first (coord ξ))
def harmonicRight (ξ : Plane) := plane (second (coord ξ))

theorem both_harmonic (ξ : Plane) :
    LocalEquation 7 1 0 (harmonicLeft ξ) ∧ LocalEquation 7 1 0 (harmonicRight ξ) := by
  have hh := pair_square (coord ξ)
  rw [← basis_identification,← basis_identification] at hh
  exact ⟨weak_plane _ hh.1,weak_plane _ hh.2⟩

theorem exact_phase (ξ x : Plane) :
    harmonicLeft ξ x*harmonicRight ξ x =
      Complex.exp (-Complex.I*(inner ℝ x ξ:ℂ)) := by
  change Complex.exp ((-Complex.I*conj (coord ξ)/2)*coord x)*
    Complex.exp ((-Complex.I*coord ξ/2)*conj (coord x)) = _
  rw [← Complex.exp_add,← coord_inner]
  congr 1
  simp only [Complex.inner,Complex.re_eq_add_conj,map_mul,starRingEnd_apply,star_star]
  ring

theorem exponential_size {A : Exponent} {ξ : Plane}
    (h : ∀ x, ‖A x‖ ≤ ‖ξ‖*‖x‖/2) :
    diskNorm 7 (plane A) ≤ Real.exp (7*‖ξ‖/2)*volumeFactor 7 := by
  apply disk_sup (plane_cont A) (Real.exp_pos _).le
  intro x hx
  rw [plane,Complex.norm_exp,Real.exp_le_exp]
  have hh := (Complex.re_le_norm (A x)).trans (h x)
  nlinarith [mul_le_mul_of_nonneg_left hx.le (norm_nonneg ξ)]

theorem initial_product (ξ : Plane) :
    diskNorm 7 (harmonicLeft ξ)*diskNorm 7 (harmonicRight ξ) ≤
      volumeFactor 7^2 * Real.exp (7*‖ξ‖) := by
  have hh (x) := pair_norm (coord ξ) x
  simp only [coord_length] at hh
  have hl : diskNorm 7 (harmonicLeft ξ) ≤ Real.exp (7*‖ξ‖/2)*volumeFactor 7 :=
    exponential_size (fun x ↦ (hh x).1)
  have hr : diskNorm 7 (harmonicRight ξ) ≤ Real.exp (7*‖ξ‖/2)*volumeFactor 7 :=
    exponential_size (fun x ↦ (hh x).2)
  apply (mul_le_mul hl hr (disk_nonneg _ _) ((disk_nonneg _ _).trans hl)).trans_eq
  rw [mul_mul_mul_comm,← Real.exp_add,add_halves,pow_two,mul_comm]

#print axioms coord_length
#print axioms coord_inner
#print axioms basis_identification
#print axioms both_harmonic
#print axioms exact_phase
#print axioms exponential_size
#print axioms initial_product

end Helmholtz.Direct.Comparison
end
