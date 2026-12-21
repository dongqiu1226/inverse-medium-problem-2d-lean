import RayNormal

/-!
Lemma 5.7 (lem:stationary), Schur estimate for actual L² functions on the
unit disk. Only row and column integrability of a measurable kernel and
scalar bounds for these integrals enter the argument. Classification C.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Real

abbrev square := area.prod area

def Rows (K : Kernel) (B : ℝ) : Prop :=
  ∀ᵐ x ∂area, Integrable (K x) area ∧ (∫ y, |K x y| ∂area) ≤ B

def flipK (K : Kernel) : Kernel := fun x y => K y x

def Schur (K : Kernel) (B : ℝ) : Prop :=
  0 ≤ B ∧ Measurable (Function.uncurry K) ∧ Rows K B ∧ Rows (flipK K) B

def major (K : Kernel) (v : Contrast) (p : Plane × Plane) : ℝ :=
  |K p.1 p.2| * (v p.1)^2

def score (K : Kernel) (v : Contrast) (p : Plane × Plane) : ℝ :=
  v p.1 * (K p.1 p.2 * v p.2)

theorem square_int (v : Contrast) :
    Integrable (fun x => (v x)^2) (volume : Measure Plane) := by
  simpa only [Real.norm_eq_abs,sq_abs] using (Lp.memLp v).norm.integrable_sq

theorem disk_energy (v : Contrast) : (∫ x, (v x)^2 ∂area) ≤ ‖v‖^2 := by
  have he : ‖v‖^2 = ∫ x, (v x)^2 := by
    simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using
      L2.inner_def (𝕜 := ℝ) v v
  rw [he]
  exact setIntegral_le_integral (square_int v) (Filter.Eventually.of_forall fun _ => sq_nonneg _)

theorem major_ge (K : Kernel) (v : Contrast) (p : Plane × Plane) :
    0 ≤ major K v p := mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem major_meas {K : Kernel} (hm : Measurable (Function.uncurry K)) (v : Contrast) :
    AEStronglyMeasurable (major K v) square := by
  have h : Measurable (fun p : Plane × Plane => v p.1) :=
    (Lp.stronglyMeasurable v).measurable.comp measurable_fst
  exact (hm.abs.mul (h.pow_const 2)).aestronglyMeasurable

theorem major_bound {K : Kernel} {B : ℝ} (hb : 0 ≤ B)
    (hm : Measurable (Function.uncurry K)) (hr : Rows K B) (v : Contrast) :
    Integrable (major K v) square ∧
      (∫ p, major K v p ∂square) ≤ B * ‖v‖^2 := by
  have hmj := major_meas hm v
  have hsq : Integrable (fun x => B * (v x)^2) area :=
    (square_int v).restrict.const_mul B
  have hint : ∀ᵐ x ∂area, Integrable (fun y => major K v (x,y)) area := by
    filter_upwards [hr] with x hx
    exact hx.1.abs.mul_const ((v x)^2)
  have hbd : ∀ᵐ x ∂area, (∫ y, major K v (x,y) ∂area) ≤ B * (v x)^2 := by
    filter_upwards [hr] with x hx
    change (∫ y, |K x y| * (v x)^2 ∂area) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  have hi : Integrable (major K v) square := by
    refine (integrable_prod_iff hmj).mpr ⟨hint,
      hsq.mono' hmj.norm.integral_prod_right' ?_⟩
    filter_upwards [hbd] with x hx
    have he : (fun y => ‖major K v (x,y)‖) = fun y => major K v (x,y) := by
      funext y
      exact (Real.norm_eq_abs _).trans (abs_of_nonneg (major_ge _ _ _))
    change ‖∫ y, ‖major K v (x,y)‖ ∂area‖ ≤ _
    rw [he,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun y => major_ge K v (x,y))]
    exact hx
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left hsq hbd).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (disk_energy v) hb

theorem major_both {K : Kernel} {B : ℝ} (hs : Schur K B) (v : Contrast) :
    Integrable (fun p => |K p.1 p.2| * (v p.2)^2) square ∧
      (∫ p, |K p.1 p.2| * (v p.2)^2 ∂square) ≤ B * ‖v‖^2 := by
  have hm : Measurable (Function.uncurry (flipK K)) := hs.2.1.comp measurable_swap
  obtain ⟨hi,hb⟩ := major_bound hs.1 hm hs.2.2.2 v
  refine ⟨hi.swap,?_⟩
  change (∫ p, major (flipK K) v p.swap ∂area.prod area) ≤ _
  rw [integral_prod_swap]
  exact hb

theorem score_point (K : Kernel) (v : Contrast) (p : Plane × Plane) :
    ‖score K v p‖ ≤ (major K v p + |K p.1 p.2| * (v p.2)^2) * (1/2) := by
  rw [Real.norm_eq_abs,score,abs_mul,abs_mul,major]
  have h : |v p.1| * |v p.2| ≤ ((v p.1)^2+(v p.2)^2) * (1/2) := by
    nlinarith [sq_nonneg (|v p.1|-|v p.2|),sq_abs (v p.1),sq_abs (v p.2)]
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (K p.1 p.2))]

theorem score_meas {K : Kernel} (hm : Measurable (Function.uncurry K)) (v : Contrast) :
    AEStronglyMeasurable (score K v) square := by
  have hv := (Lp.stronglyMeasurable v).measurable
  exact ((hv.comp measurable_fst).mul (hm.mul (hv.comp measurable_snd))).aestronglyMeasurable

theorem score_integral {K : Kernel} {v : Contrast} (hi : Integrable (score K v) square) :
    (∫ p, score K v p ∂square) = form K v := by
  rw [integral_prod _ hi,form,pairing]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ y, v x * (K x y * v y) ∂area) = _
  rw [integral_const_mul]

theorem schur_form {K : Kernel} {B : ℝ} (hs : Schur K B) (v : Contrast) :
    Integrable (score K v) square ∧ |form K v| ≤ B * ‖v‖^2 := by
  obtain ⟨hi,hb⟩ := major_bound hs.1 hs.2.1 hs.2.2.1 v
  obtain ⟨hi',hb'⟩ := major_both hs v
  have hd := (hi.add hi').mul_const ((1:ℝ)/2)
  have h : ∀ᵐ p ∂square, ‖score K v p‖ ≤
      (major K v p + |K p.1 p.2| * (v p.2)^2) * (1/2) :=
    Filter.Eventually.of_forall (score_point K v)
  have hf : Integrable (score K v) square := hd.mono' (score_meas hs.2.1 v) h
  refine ⟨hf,?_⟩
  rw [← score_integral hf,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hf.norm hd h).trans ?_)
  simp only [Pi.add_apply,integral_mul_const,integral_add hi hi']
  linarith

#print axioms square_int
#print axioms disk_energy
#print axioms major_ge
#print axioms major_meas
#print axioms major_bound
#print axioms major_both
#print axioms score_point
#print axioms score_meas
#print axioms score_integral
#print axioms schur_form
end Helmholtz.Interfaces.RayForms
end
