import Helmholtz.P1S5Young
import Helmholtz.P1S5Singular

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
Absolute convergence and L² estimates for the remainder after extending by
a cutoff. The convolution majorant need only dominate off the diagonal.
-/
noncomputable section
namespace Helmholtz.P1S5Kernel
open Helmholtz.Data Helmholtz.P1S5Young Helmholtz.P1S5Riesz MeasureTheory Filter
set_option maxHeartbeats 1100000

abbrev Matrix := Plane → Plane → ℝ

structure Bound (D : Plane → ℝ) (A : Matrix) : Prop where
  pos : ∀ z, 0 ≤ D z
  even : ∀ x y, D (x-y) = D (y-x)
  has : Integrable D
  meas : Measurable (Function.uncurry A)
  size : ∀ x y, x ≠ y → |A x y| ≤ D (x-y)

def raw (A : Matrix) (v : Contrast) (x : Plane) := ∫ y, A x y * v y
def M (D : Plane → ℝ) := 1 + ∫ z, D z

variable {D : Plane → ℝ} {A : Matrix}

theorem real_energy (v : Contrast) : ‖v‖^2 = ∫ x, (v x)^2 := by
  simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using
    L2.inner_def (𝕜 := ℝ) v v

theorem real_int (v : Contrast) : Integrable (fun x => (v x)^2) volume := by
  simpa only [Real.norm_eq_abs,sq_abs] using (Lp.memLp v).norm.integrable_sq

theorem Bound.mass (ha : Bound D A) : 0 < M D :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg ha.pos)

theorem Bound.adjoint (ha : Bound D A) : Bound D (Function.swap A) := by
  refine ⟨ha.pos,ha.even,ha.has,ha.meas.comp measurable_swap,?_⟩
  intro x y h
  rw [ha.even]
  exact ha.size y x h.symm

theorem major_int (hi : Integrable D) (v : Contrast) :
    Integrable (fun p : Plane × Plane => (v p.2)^2 * D (p.1-p.2))
      (volume.prod volume) :=
  (real_int v).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hi

theorem Bound.row (ha : Bound D A) (v : Contrast) :
    ∀ᵐ x ∂volume, Integrable (fun y => A x y * v y) ∧
      |raw A v x|^2 ≤ M D * (∫ y, (v y)^2 * D (x-y)) := by
  filter_upwards [(major_int ha.has v).prod_right_ae] with x hx
  have hi : Integrable (fun y => (v y)^2 * D (x-y)) := hx
  have hD := ha.has.comp_sub_left x
  have hm := (Lp.stronglyMeasurable v).measurable
  have hn : Integrable (fun y => D (x-y) * |v y|) := by
    refine (hD.add hi).mono' ((hD.aestronglyMeasurable).mul hm.abs.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (ha.pos _) (abs_nonneg _)),Pi.add_apply]
    have h : |v y| ≤ 1+(v y)^2 :=
      by nlinarith [sq_nonneg (|v y|-1),sq_abs (v y)]
    simpa [mul_add,mul_comm] using mul_le_mul_of_nonneg_left h (ha.pos (x-y))
  have hb : ∀ᵐ y ∂volume, ‖A x y * v y‖ ≤ D (x-y) * |v y| := by
    filter_upwards [off_point x] with y hy
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (ha.size _ _ hy.symm) (abs_nonneg _)
  have hA : Measurable (A x) := ha.meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨hn.mono' (hA.mul hm).aestronglyMeasurable hb,?_⟩
  have hraw := norm_integral_le_of_norm_le hn hb
  rw [Real.norm_eq_abs] at hraw
  have he : M D = 1 + ∫ y, D (x-y) := by rw [integral_sub_left_eq_self D volume x,M]
  have hi' : Integrable (fun y => D (x-y) * |v y|^2) := by
    simpa only [sq_abs,mul_comm] using hi
  have hs := average_square (abs_nonneg (raw A v x)) (fun y => ha.pos (x-y))
    (fun y => abs_nonneg (v y)) hD hi' he (by rw [zero_add];exact hraw : _ ≤ (0:ℝ) + _)
  simpa [sq_abs,mul_comm] using hs

theorem Bound.l2 (ha : Bound D A) (v : Contrast) :
    MemLp (raw A v) 2 volume ∧ (∫ x, (raw A v x)^2) ≤ (M D)^2 * ‖v‖^2 := by
  let g := fun x => M D * (∫ y, (v y)^2 * D (x-y))
  have hi : Integrable g := (major_int ha.has v).integral_prod_left.const_mul _
  have hm : AEStronglyMeasurable (raw A v) volume :=
    (ha.meas.mul ((Lp.stronglyMeasurable v).measurable.comp
      measurable_snd)).aestronglyMeasurable.integral_prod_right'
  have hb : ∀ᵐ x ∂volume, (raw A v x)^2 ≤ g x := by
    filter_upwards [ha.row v] with x hx
    exact (sq_abs _).symm.trans_le hx.2
  have hf : Integrable (fun x => (raw A v x)^2) :=
    hi.mono_nonneg (hm.pow 2) (Eventually.of_forall fun _ => sq_nonneg _) hb
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr
    (by simpa only [Real.norm_eq_abs,sq_abs] using hf),(integral_mono_ae hf hi hb).trans ?_⟩
  have he : (∫ x, ∫ y, (v y)^2 * D (x-y)) = ‖v‖^2 * (∫ z, D z) := by
    rw [real_energy]
    exact integral_convolution (ContinuousLinearMap.mul ℝ ℝ) (real_int v) ha.has
  unfold g
  rw [integral_const_mul,he,sq (M D),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha.mass.le
  unfold M
  nlinarith [sq_nonneg ‖v‖]

#print axioms real_energy
#print axioms real_int
#print axioms Bound.mass
#print axioms Bound.adjoint
#print axioms major_int
#print axioms Bound.row
#print axioms Bound.l2
end Helmholtz.P1S5Kernel
end
