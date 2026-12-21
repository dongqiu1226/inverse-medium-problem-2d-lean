import NextA2Moments
import ScScaleSchur

/-! One Schur majorant for all kernels used in Proposition 4.1.
The first moment majorant loses exactly one power of h. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (diagonalTail diagonalScale diag_mass diag_continuous diag_pos)
open scoped Real Topology ContDiff

def base (h B : ℝ) (z : Plane) := (h^2)⁻¹*(B*tail4 ‖h⁻¹ • z‖)

def Tails (W : ℝ) :=
  ∀ x : Plane, Integrable (fun y => radialTail (dist x y)) ∧
    (∫ y, radialTail (dist x y)) ≤ W

variable {h B W C : ℝ}

theorem base_cont (h B : ℝ) : Continuous (base h B) := by
  unfold base tail4 radialTail
  fun_prop (disch := intros; positivity)

theorem base_nn (hb : 0 ≤ B) (h : ℝ) (z : Plane) : 0 ≤ base h B z := by
  unfold base tail4 radialTail
  positivity

theorem tail_formula (h : ℝ) (z : Plane) :
    diagonalTail h 0 z = (h^2)⁻¹*radialTail ‖h⁻¹ • z‖ := by
  rw [diagonalTail,diagonalScale,zero_sub,smul_neg,norm_neg]

theorem tail_max (h : ℝ) (z : Plane) : diagonalTail h 0 z ≤ (h^2)⁻¹ := by
  rw [tail_formula,radialTail]
  exact mul_le_of_le_one_right (by positivity)
    (div_le_self zero_le_one (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))

theorem base_le (hb : 0 ≤ B) (h : ℝ) (z : Plane) :
    base h B z ≤ B * diagonalTail h 0 z := by
  rw [base,tail_formula,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail4_le (norm_nonneg _)) hb) (by positivity)

theorem base_first (hh : 0 < h) (hb : 0 ≤ B) (z : Plane) :
    ‖z‖ * base h B z ≤ (h*B) * diagonalTail h 0 z := by
  have he : h * ‖h⁻¹ • z‖ = ‖z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ h⁻¹),mul_inv_cancel_left₀ hh.ne']
  rw [base,tail_formula]
  calc
    _ = h*B*(h^2)⁻¹*(‖h⁻¹ • z‖*tail4 ‖h⁻¹ • z‖) := by rw [← he];ring
    _ ≤ h*B*(h^2)⁻¹*radialTail ‖h⁻¹ • z‖ :=
      mul_le_mul_of_nonneg_left (first_tail4 (norm_nonneg _)) (by positivity)
    _ = _ := by ring

def commonEnvelope (hh : 0 < h) (hu : h ≤ 1) (hb : 0 ≤ B)
    (ht : Tails W) (hc : B*W ≤ C) : Envelope h C := by
  have hi := (diag_mass hh hu ht 0).1
  have hm := (diag_mass hh hu ht 0).2
  have hp : Integrable (base h B) :=
    (hi.const_mul B).mono_nonneg (base_cont h B).aestronglyMeasurable
      (Eventually.of_forall (base_nn hb h)) (Eventually.of_forall (base_le hb h))
  have hi' := hi.const_mul (h*B)
  refine ⟨base h B,fun z => h*B*diagonalTail h 0 z,B*(h^2)⁻¹,by positivity,
    base_cont _ _,continuous_const.mul (diag_continuous hh _),base_nn hb h,
    base_first hh hb,?_,?_,hp,hi',?_,?_⟩
  · intro z
    exact (base_le hb h z).trans (mul_le_mul_of_nonneg_left (tail_max _ _) hb)
  · intro z
    exact mul_le_mul (mul_le_of_le_one_left hb hu) (tail_max h z) (diag_pos hh _ _).le hb
  · refine (integral_mono hp (hi.const_mul B) (base_le hb h)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hm hb).trans hc
  rw [integral_const_mul,mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hm hb).trans hc) hh.le

theorem physical_scale (t : Plane → ℂ) (hh : 0 < h) (z : Plane) :
    physical t h z = ((h^2:ℝ):ℂ)⁻¹ * planeProfile t (h⁻¹ • z) := by
  simpa only [sub_zero,physical,convolutionKernel] using
    inverse_scale physical_dilation t hh z 0

theorem physical_bound {t : Plane → ℂ} (hh : 0 < h)
    (ht : ∀ z, ‖planeProfile t z‖ ≤ B*tail4 ‖z‖) (z : Plane) :
    ‖physical t h z‖ ≤ base h B z := by
  rw [physical_scale _ hh,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),base]
  exact mul_le_mul_of_nonneg_left (ht _) (by positivity)

theorem physical_bound_sub {t s : Plane → ℂ} {L : ℝ} (hh : 0 < h)
    (ht : ∀ z, ‖planeProfile t z - planeProfile s z‖ ≤ L*(B*tail4 ‖z‖)) (z : Plane) :
    ‖physical t h z - physical s h z‖ ≤ L*base h B z := by
  rw [physical_scale _ hh,physical_scale _ hh,← mul_sub,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),base,mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (ht _) (by positivity)

theorem base_mono (h : ℝ) {B' : ℝ} (hb : B ≤ B') (z : Plane) :
    base h B z ≤ base h B' z :=
  mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb (tail4_pos (norm_nonneg _)).le) (by positivity)
end Helmholtz.Nontrapping.ShellGain.Arc
end
