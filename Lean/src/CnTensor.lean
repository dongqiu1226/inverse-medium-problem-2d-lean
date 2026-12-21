import CnPairBilinear

/-!
The tensor of the two arclength L² inputs has the product norm. The
Cauchy–Schwarz estimate is applied to actual sesquilinear inner products
of the moduli, preserving the bilinear physical form before taking norms.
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


abbrev AngularKernel := ℝ × ℝ → ℂ
abbrev SquareSpace := Lp ℝ 2 (ν.prod ν)

theorem angle_energy (g : CircleL2) : (∫ θ, ‖g θ‖^2 ∂ν) = ‖g‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem tensor_integrable (g f : CircleL2) :
    Integrable (tensor g f) (ν.prod ν) := by
  letI := finite_arc
  exact (density_integrable g).mul_prod (density_integrable f)

theorem tensor_square (g f : CircleL2) :
    Integrable (fun z ↦ ‖tensor g f z‖^2) (ν.prod ν) ∧ squareMass (tensor g f) = ‖g‖*‖f‖ := by
  letI := finite_arc
  have hi (v : CircleL2) := (memLp_two_iff_integrable_sq_norm
    (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
  have he := (hi g).mul_prod (hi f)
  have hh (z) : ‖tensor g f z‖^2 = ‖g z.1‖^2 * ‖f z.2‖^2 := by
    rw [tensor,norm_mul,mul_pow]
  simp_rw [squareMass,hh]
  refine ⟨he,?_⟩
  rw [integral_prod _ he]
  simp only [integral_const_mul,integral_mul_const,angle_energy]
  rw [← mul_pow,Real.sqrt_sq (by positivity)]

variable {P Q : AngularKernel}

theorem square_space (hm : AEStronglyMeasurable P (ν.prod ν))
    (hi : Integrable (fun z ↦ ‖P z‖^2) (ν.prod ν)) :
    ∃ v : SquareSpace, ‖v‖ = squareMass P ∧ ∀ᵐ z ∂ν.prod ν, v z = ‖P z‖ := by
  have hj := ((memLp_two_iff_integrable_sq_norm hm).mpr hi).norm
  let v := hj.toLp (fun z ↦ ‖P z‖)
  have he : ∀ᵐ z ∂ν.prod ν, v z = ‖P z‖ := hj.coeFn_toLp
  have hh : ‖v‖^2 = ∫ z, ‖P z‖^2 ∂ν.prod ν := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [real_inner_self_eq_norm_sq,hz,Real.norm_of_nonneg (norm_nonneg _)]
  exact ⟨v,by rw [squareMass,← hh,Real.sqrt_sq (norm_nonneg _)],he⟩

theorem square_pairing (hp : AEStronglyMeasurable P (ν.prod ν))
    (hq : AEStronglyMeasurable Q (ν.prod ν))
    (hi : Integrable (fun z ↦ ‖P z‖^2) (ν.prod ν))
    (hj : Integrable (fun z ↦ ‖Q z‖^2) (ν.prod ν)) :
    Integrable (fun z ↦ P z*Q z) (ν.prod ν) ∧
      ‖∫ z, P z*Q z ∂ν.prod ν‖ ≤ squareMass P*squareMass Q := by
  constructor
  · apply (hi.add hj).mono' (hp.mul hq)
    filter_upwards with z
    rw [Pi.mul_apply,Pi.add_apply,norm_mul]
    nlinarith [sq_nonneg (‖P z‖-‖Q z‖),sq_nonneg ‖P z‖,sq_nonneg ‖Q z‖]
  · obtain ⟨v,hv,he⟩ := square_space hp hi
    obtain ⟨w,hw,hf⟩ := square_space hq hj
    apply (norm_integral_le_integral_norm _).trans
    have hh : (∫ z, ‖P z*Q z‖ ∂ν.prod ν) = inner ℝ v w := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [he,hf] with z hz hy
      rw [norm_mul,hz,hy,Real.inner_apply,mul_comm]
    rw [hh,← hv,← hw]
    exact real_inner_le_norm _ _

#print axioms angle_energy
#print axioms tensor_integrable
#print axioms tensor_square
#print axioms square_space
#print axioms square_pairing

end Helmholtz.Direct.Comparison
end
