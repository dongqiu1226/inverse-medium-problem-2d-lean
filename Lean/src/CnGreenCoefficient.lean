import CnFourierProjection

/-!
Lemma 2.3, lines 513–528 and 533. Apply Graf inside a larger circle, but
use the Nicholson comparison at the intermediate radius. This avoids assuming
a differentiated outgoing expansion or a uniform estimate close to a caustic.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


open Helmholtz.Optimality.AngularParity.Disk (pointKernel cylindrical signedFactor bessel)
open Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Simple.CircularData (character)

variable {H : Profile} {a b k : ℝ} {z : Plane}

def kernelLine (H : Profile) (k b : ℝ) (z : Plane) : Slice :=
  fun t ↦ (Real.sqrt k:ℂ) * pointKernel H k b t z

def freeColumn (H : Profile) (k b : ℝ) (z : Plane) (j : ℤ) :=
  Complex.I/4 * signedFactor H (k*b) j * cylindrical k j z

theorem column_norm (H : Profile) (k b : ℝ) (z : Plane) (j : ℤ) :
    ‖freeColumn H k b z j‖ = ‖H j.natAbs (k*b)‖ * ‖cylindrical k j z‖/4 := by
  unfold freeColumn signedFactor
  split_ifs <;> simp [norm_mul,norm_div] <;> ring

theorem graf_column (hg : InteriorGraf H k b) (hz : ‖z‖ < b) (j : ℤ) :
    normalized (fun t ↦ pointKernel H k b t z) j = freeColumn H k b z (-j) := by
  apply infinite_project
  intro θ
  simpa only [character_phase,freeColumn] using hg θ z hz

theorem kernel_column (hg : InteriorGraf H k b) (hz : ‖z‖ < b) (j : ℤ) :
    ‖normalized (kernelLine H k b z) j‖ = Real.sqrt k * ‖freeColumn H k b z (-j)‖ := by
  have he : normalized (kernelLine H k b z) j =
      (Real.sqrt k:ℂ)*normalized (fun t ↦ pointKernel H k b t z) j := by
    unfold normalized kernelLine
    rw [raw_scale,mul_div_assoc]
  rw [he,graf_column hg hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem compare_product (h : Nicholson H) {q : ℝ} (hq : 0 ≤ q) (h₁ : q < 1)
    (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (hz : ‖z‖ ≤ q*a)
    (j : ℤ) (hj : splitRatio q * (k*a) ≤ (j.natAbs:ℝ)) :
    ‖freeColumn H k b z j‖ ≤
      (2/Real.sqrt ((1-splitRatio q)*(k*a)) * geometric q^j.natAbs)/4 := by
  have hy : k*‖z‖ ≤ q*(k*a) :=
    (mul_le_mul_of_nonneg_left hz hk.le).trans_eq (by ring)
  have he := high_product h hq h₁ (mul_pos hk ha)
    (mul_nonneg hk.le (norm_nonneg z)) hy hj
  rw [column_norm]
  exact div_le_div_of_nonneg_right ((mul_le_mul
    (radial_mono h j.natAbs (mul_pos hk ha) (mul_le_mul_of_nonneg_left hab hk.le))
    (cylindrical_abs k j z) (norm_nonneg _) (norm_nonneg _)).trans he) (by norm_num)

#print axioms column_norm
#print axioms graf_column
#print axioms kernel_column
#print axioms compare_product

end Helmholtz.Direct.Comparison
end
