import Helmholtz.P1S6Laplacian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Lemma 6.3, lines 2513–2555. Class C. Rescaling a single unit-wavenumber fundamental solution. The external input is only the distribution identity at the origin on the full plane. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open InnerProductSpace Laplacian Filter
variable {t : ℝ} (z : ℂ) (f : CompactTest)

def Fundamental (B : ℂ → ℂ) :=
  ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ y : ℂ, B (‖y‖:ℂ) * kinetic 1 φ y) = φ 0

def rescaleTest (z : ℂ) (t : ℝ) (f : CompactTest) := fun y => f.val (z + t • y)

theorem rescale_smooth (t : ℝ) : ContDiff ℝ ∞ (rescaleTest z t f) :=
  by
  have h : ContDiff ℝ ∞ (fun y : ℂ => z+t • y) := by fun_prop
  exact f.property.1.comp h

theorem rescale_compact (ht : 0 < t) : HasCompactSupport (rescaleTest z t f) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:ℂ) ((4+‖z‖)/t))
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ ht,mul_comm]
  have hz : ‖z + t • y‖ ≤ 4 := le_of_not_gt (fun h => hy (f.property.2 _ h))
  have he := norm_sub_le (z + t • y) z
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at he
  exact he.trans (add_le_add_left hz _)

theorem kinetic_rescale (t : ℝ) (y : ℂ) :
    kinetic 1 (rescaleTest z t f) y = kinetic t f.val (z + t • y) := by
  have hf : ContDiff ℝ 2 (fun x => f.val (z+x)) :=
    (contDiff_infty.mp f.property.1 2).comp (contDiff_const.add contDiff_id)
  have he : iteratedFDeriv ℝ 2 (rescaleTest z t f) y =
      t^2 • iteratedFDeriv ℝ 2 f.val (z + t • y) := by
    rw [← iteratedFDeriv_comp_add_left]
    exact congrFun (iteratedFDeriv_comp_const_smul t hf) y
  rw [kinetic,kinetic,laplacian_eq_iteratedFDeriv_complexPlane,
    laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [he]
  simp only [_root_.smul_apply,one_pow,neg_smul,one_smul,smul_add,rescaleTest]

theorem fundamental_scaled {B : ℂ → ℂ} (hb : Fundamental B) (ht : 0 < t) :
    (∫ y : ℂ, ((t^2:ℝ)⁻¹ • B ((‖z-y‖:ℂ)/(t:ℂ))) * kinetic t f.val y) = f.val z := by
  let g := fun y : ℂ => B ((‖z-y‖:ℂ)/(t:ℂ)) * kinetic t f.val y
  have he : (∫ y : ℂ, g (z + t • y)) = (t^2:ℝ)⁻¹ • ∫ y : ℂ, g y := by
    rw [Measure.integral_comp_smul_of_nonneg volume (fun y => g (z+y)) t (hR:=ht.le),
      Complex.finrank_real_complex,integral_add_left_eq_self]
  simp_rw [smul_mul_assoc]
  rw [integral_smul]
  change (t^2:ℝ)⁻¹ • (∫ y : ℂ, g y) = _
  rw [← he]
  have he' := hb (rescaleTest z t f) (rescale_smooth z f t) (rescale_compact z f ht)
  rw [show rescaleTest z t f 0 = f.val z by simp [rescaleTest]] at he'
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) he'
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  dsimp only [g]
  rw [kinetic_rescale,← norm_sub_rev (z + t • y) z,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht,Complex.ofReal_mul,mul_div_cancel_left₀ _ ht']

#print axioms Fundamental
#print axioms rescale_smooth
#print axioms rescale_compact
#print axioms kinetic_rescale
#print axioms fundamental_scaled
end Helmholtz.Instability.P1HS

