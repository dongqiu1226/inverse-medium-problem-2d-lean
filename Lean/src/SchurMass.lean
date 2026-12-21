import UniformGreenRows

/- An absolute Schur estimate for the disk product measure. We use
nonnegative integrals to establish finiteness before returning to the
ordinary integral. Both the row and the column estimates allow null sets. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.LocalResolvent
open Virial

open scoped ENNReal
variable {μ : Measure Plane} [SFinite μ]

def rowCap (μ : Measure Plane) (W : Plane × Plane → ℝ) (D : ℝ) : Prop :=
  ∀ᵐ x ∂μ, Integrable (fun y => W (x,y)) μ ∧ (∫ y, W (x,y) ∂μ) ≤ D

def lnon (μ : Measure Plane) (f : Wave) :=
  ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ

theorem row_lintegral {W : Plane × Plane → ℝ} {D : ℝ}
    (hw : Measurable W) (hp : ∀ z, 0 ≤ W z)
    (hr : rowCap μ W D) {f : Wave} (hf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal (‖f z.1‖^2) * ENNReal.ofReal (W z) ∂μ.prod μ) ≤
      lnon μ f * ENNReal.ofReal D := by
  have hM : Measurable (fun z : Plane × Plane =>
      ENNReal.ofReal (‖f z.1‖^2) * ENNReal.ofReal (W z)) := by unfold Wave at f; fun_prop
  have hF : Measurable (fun x => ENNReal.ofReal (‖f x‖^2)) := (hf.norm.pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ hM.aemeasurable,lnon,← lintegral_mul_const _ hF]
  apply lintegral_mono_ae
  filter_upwards [hr] with x hx
  have hu : Measurable (fun y => ENNReal.ofReal (W (x,y))) := by unfold Wave at f; fun_prop
  rw [lintegral_const_mul _ hu,← ofReal_integral_eq_lintegral_ofReal hx.1
    (Eventually.of_forall (fun y => hp (x,y)))]
  gcongr
  exact hx.2

theorem column_lintegral {W : Plane × Plane → ℝ} {D : ℝ}
    (hw : Measurable W) (hp : ∀ z, 0 ≤ W z)
    (hc : rowCap μ (fun z => W z.swap) D) {f : Wave} (hf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal (‖f z.2‖^2) * ENNReal.ofReal (W z) ∂μ.prod μ) ≤
      lnon μ f * ENNReal.ofReal D := by
  have hM : Measurable (fun z : Plane × Plane =>
      ENNReal.ofReal (‖f z.2‖^2) * ENNReal.ofReal (W z)) := by unfold Wave at f; fun_prop
  have hF : Measurable (fun x => ENNReal.ofReal (‖f x‖^2)) := (hf.norm.pow_const 2).ennreal_ofReal
  rw [lintegral_prod_symm _ hM.aemeasurable,lnon,← lintegral_mul_const _ hF]
  apply lintegral_mono_ae
  filter_upwards [hc] with y hy
  have hu : Measurable (fun x => ENNReal.ofReal (W (x,y))) := by unfold Wave at f; fun_prop
  have hi : Integrable (fun x => W (x,y)) μ := hy.1
  rw [lintegral_const_mul _ hu,← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun x => hp (x,y)))]
  gcongr
  exact hy.2

def absForm (W : Plane × Plane → ℝ) (f : Wave) (z : Plane × Plane) :=
  W z * ‖f z.1‖ * ‖f z.2‖

theorem schur_lintegral {W : Plane × Plane → ℝ} {D : ℝ}
    (hw : Measurable W) (hp : ∀ z, 0 ≤ W z)
    (hr : rowCap μ W D) (hc : rowCap μ (fun z => W z.swap) D)
    {f : Wave} (hf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal (absForm W f z) ∂μ.prod μ) ≤
      lnon μ f * ENNReal.ofReal D := by
  let A := fun z : Plane × Plane => ENNReal.ofReal (‖f z.1‖^2)*ENNReal.ofReal (W z)
  let B := fun z : Plane × Plane => ENNReal.ofReal (‖f z.2‖^2)*ENNReal.ofReal (W z)
  have hA : Measurable A := by unfold A; unfold Wave at f; fun_prop
  have hl (z : Plane × Plane) : ENNReal.ofReal (absForm W f z) ≤
      ENNReal.ofReal (1/2) * (A z+B z) := by
    have ht : absForm W f z ≤
        1/2 * (‖f z.1‖^2*W z + ‖f z.2‖^2*W z) := by
      unfold absForm
      linarith [mul_nonneg (sq_nonneg (‖f z.1‖-‖f z.2‖)) (hp z)]
    have hW := hp z
    have h := ENNReal.ofReal_le_ofReal ht
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_mul (sq_nonneg _)] at h
    exact h
  apply (lintegral_mono hl).trans
  have hB : Measurable B := by unfold B; unfold Wave at f; fun_prop
  have hab : Measurable (fun z => A z + B z) := hA.add hB
  rw [lintegral_const_mul _ hab,lintegral_add_left hA]
  let a := lnon μ f * ENNReal.ofReal D
  have hu : ENNReal.ofReal (1/2)*(a+a) = a := by
    rw [← two_mul,← mul_assoc,show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  have ht : (∫⁻ z, A z ∂μ.prod μ) + (∫⁻ z, B z ∂μ.prod μ) ≤ a+a :=
    add_le_add (row_lintegral hw hp hr hf) (column_lintegral hw hp hc hf)
  exact (mul_le_mul le_rfl ht bot_le bot_le).trans_eq hu

#print axioms row_lintegral
#print axioms column_lintegral
#print axioms schur_lintegral
end Helmholtz.Concentration.LocalResolvent
end
