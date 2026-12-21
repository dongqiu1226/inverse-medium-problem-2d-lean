import CnOpticalFlow
import Helmholtz.Concentration

/-!
Lemma 2.1, Appendix A lines 2661–2677 and line 664. Cartesian area, arbitrary orthogonal frames, and the two-dimensional dilation formula. The only conversion between EuclideanSpace and the product measure is isolated here.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace


def axisMap (O : Frame) : ℝ × ℝ ≃ᵐ Plane where
  toFun p := point O p.1 p.2
  invFun z := (foot O z,height O z)
  left_inv p := by
    simp only [foot,height,point,O.symm_apply_apply,pair_zero,pair_one]
  right_inv z := point_back O z
  measurable_toFun := by
    have h : Continuous (fun p : ℝ × ℝ ↦ point O p.1 p.2) :=
      O.continuous.comp (by unfold pair; fun_prop)
    exact h.measurable
  measurable_invFun := by
    have h (i : Fin 2) : Continuous (fun z ↦ O.symm z i) := by
      simpa only [Function.comp_def,proj_eval] using (proj i).continuous.comp O.symm.continuous
    exact ((h 0).prodMk (h 1)).measurable

theorem standard_area :
    MeasurePreserving (fun p : ℝ × ℝ ↦ pair p.1 p.2) (volume.prod volume) volume := by
  let f := fun p : ℝ × ℝ ↦ (!₂[p.1,p.2] : Plane)
  have hf : MeasurePreserving f volume volume := by
    have h := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
    exact h
  have he : (fun p : ℝ × ℝ ↦ pair p.1 p.2) = f := by
    funext p
    ext i
    fin_cases i <;> simp [f,pair,basis]
  rw [he]
  exact hf

theorem axes_area (O : Frame) :
    MeasurePreserving (axisMap O) (volume.prod volume) volume :=
  O.measurePreserving.comp standard_area

theorem axes_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (O : Frame) (f : Plane → E) :
    (∫ p : ℝ × ℝ, f (point O p.1 p.2) ∂(volume.prod volume)) = ∫ x, f x :=
  (axes_area O).integral_comp (axisMap O).measurableEmbedding f

theorem axes_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Frame) {f : Plane → E} (h : Integrable f) :
    Integrable (fun p : ℝ × ℝ ↦ f (point O p.1 p.2)) (volume.prod volume) :=
  (axes_area O).integrable_comp_of_integrable h

theorem dilation {c : ℝ} (hc : 0 < c) (f : Fn) :
    (∫ x : Plane, f (c • x)) = (c^2)⁻¹ * ∫ x, f x := by
  have h := Measure.integral_comp_smul (volume : Measure Plane) f c
  simpa [Plane,smul_eq_mul,abs_of_pos hc,abs_of_nonneg (sq_nonneg c)] using h

theorem dilated_integral {c : ℝ} (hc : 0 < c) (f : Fn) :
    (∫ x : Plane, c^2*f (c • x)) = ∫ x, f x := by
  rw [integral_const_mul,dilation hc,mul_inv_cancel_left₀ (by positivity : c^2 ≠ 0)]

theorem positive_scale_integrable {c : ℝ} (hc : 0 < c) {f : Fn}
    (hp : 0 < ∫ x, f x) : Integrable (fun x : Plane ↦ f (c • x)) := by
  by_contra hn
  have he := dilation hc f
  rw [integral_undef hn] at he
  exact (ne_of_lt (by positivity : 0 < (c^2)⁻¹ * ∫ x, f x)) he

theorem dilated_integrable {c : ℝ} (hc : 0 < c) {f : Fn}
    (h : Integrable f) (hn : ∀ x, 0 ≤ f x) :
    Integrable (fun x : Plane ↦ c^2*f (c • x)) := by
  obtain ⟨w,hw⟩ := Coarse.radial_weight
  have hi : Integrable w := hw.smooth.1.continuous.integrable_of_hasCompactSupport hw.smooth.2
  have hp : 0 < ∫ x, f x+w x := by
    rw [integral_add h hi,hw.mass]
    exact add_pos_of_nonneg_of_pos (integral_nonneg hn) zero_lt_one
  have h₁ := positive_scale_integrable hc (f := fun x ↦ f x+w x) hp
  have h₂ := positive_scale_integrable hc (f := w) (by rw [hw.mass]; exact zero_lt_one)
  have he : Integrable (fun x : Plane ↦ f (c • x)) := by
    simpa only [Pi.sub_def,add_sub_cancel_right] using h₁.sub h₂
  exact he.const_mul _

#print axioms standard_area
#print axioms axes_area
#print axioms axes_integral
#print axioms axes_integrable
#print axioms dilation
#print axioms dilated_integral
#print axioms positive_scale_integrable
#print axioms dilated_integrable

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
