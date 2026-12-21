import Helmholtz.P1S6States
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Section 6. Control on the whole transverse line for the strip.
Exponential tails are stable under the operations needed to invert the
first-order factors on the orthogonal complement of the lowest mode. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

structure Decays (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  decay : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ y : ℝ, |f y| ≤ C * Real.exp (-r * |y|)

variable {f g : ℝ → ℝ}

theorem Decays.integrable (hf : Decays f) : Integrable f := by
  obtain ⟨r,hr,C,hC,hh⟩ := hf.decay
  rw [← integrableOn_univ, ← @Iic_union_Ioi _ _ (0 : ℝ), integrableOn_union]
  constructor
  · refine ((integrableOn_exp_mul_Iic hr 0).const_mul C).mono'
      hf.smooth.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    simpa only [Real.norm_eq_abs,abs_of_nonpos (mem_Iic.mp hy),neg_mul_neg] using hh y
  · refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul C).mono'
      hf.smooth.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simpa only [Real.norm_eq_abs,abs_of_pos (mem_Ioi.mp hy)] using hh y

theorem Decays.bounded (hf : Decays f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |f y| ≤ C := by
  obtain ⟨r,hr,C,hC,hh⟩ := hf.decay
  exact ⟨C,hC,fun y => (hh y).trans (mul_le_of_le_one_right hC
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg y))))⟩

theorem Decays.add (hf : Decays f) (hg : Decays g) :
    Decays (fun y => f y + g y) := by
  obtain ⟨r,hr,C,hC,hf'⟩ := hf.decay
  obtain ⟨s,hs,D,hD,hg'⟩ := hg.decay
  refine ⟨hf.smooth.add hg.smooth,min r s,lt_min hr hs,C+D,add_nonneg hC hD,fun y => ?_⟩
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((hf' y).trans ?_) ((hg' y).trans ?_))
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg _))) hC
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (abs_nonneg _))) hD

theorem Decays.mul_bounded (hg : Decays g) (hf : ContDiff ℝ ∞ f)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ y, |f y| ≤ D) :
    Decays (fun y => f y * g y) := by
  obtain ⟨r,hr,C,hC,hh⟩ := hg.decay
  refine ⟨hf.mul hg.smooth,r,hr,D*C,mul_nonneg hD hC,fun y => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (h y) (hh y) (abs_nonneg _) hD

theorem Decays.scale (c : ℝ) (hg : Decays g) : Decays (fun y => c*g y) :=
  hg.mul_bounded contDiff_const (abs_nonneg c) (fun _ => le_rfl)

theorem Decays.neg (hg : Decays g) : Decays (fun y => -g y) := by
  simpa only [neg_one_mul] using hg.scale (-1)

theorem Decays.sub (hf : Decays f) (hg : Decays g) :
    Decays (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Decays.mul (hf : Decays f) (hg : Decays g) :
    Decays (fun y => f y * g y) := by
  obtain ⟨D,hD,h⟩ := hf.bounded
  exact hg.mul_bounded hf.smooth hD h

theorem Decays.drift (q : ℝ) (hg : Decays g) :
    Decays (fun y => q * rho y * g y) := by
  refine hg.mul_bounded (contDiff_const.mul rho_smooth) (abs_nonneg q) (fun y => ?_)
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  have h : 0 ≤ index y := by unfold index; positivity
  rw [abs_le]
  constructor <;> nlinarith [rho_index y]

#print axioms Decays.integrable
#print axioms Decays.bounded
#print axioms Decays.add
#print axioms Decays.mul_bounded
#print axioms Decays.scale
#print axioms Decays.neg
#print axioms Decays.sub
#print axioms Decays.mul
#print axioms Decays.drift
end Helmholtz.Instability.P1Strip
