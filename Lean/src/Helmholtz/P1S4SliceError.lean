import Helmholtz.P1S4PlaneWave

/-! Lemma 4.7, C. A uniform pointwise estimate after placing
the plateau on the Fourier output of one modulated slice. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Mode Helmholtz.P1S4Mask
open Helmholtz.P1Short
open scoped Real SchwartzMap
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {β : 𝓢(Plane,ℂ)} {δ h : ℝ}

theorem inverse_difference {f g : Func} (hf : Integrable f) (hg : Integrable g) (x : Plane) :
    ‖𝓕⁻ f x - 𝓕⁻ g x‖ ≤ ∫ ξ, ‖f ξ-g ξ‖ := by
  have hi {u : Func} (hu : Integrable u) : Integrable (fun ξ => mode ξ x * u ξ) := by
    refine hu.norm.mono' ((mode_continuous.comp (show Continuous
      (fun ξ : Plane => (ξ,x)) by fun_prop)).aestronglyMeasurable.mul
        hu.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [norm_mul,mode_norm,one_mul]
  rw [Real.fourierInv_eq,Real.fourierInv_eq]
  simp only [Circle.smul_def,smul_eq_mul]
  change ‖(∫ ξ, mode ξ x * f ξ) - (∫ ξ, mode ξ x * g ξ)‖ ≤ _
  rw [← integral_sub (hi hf) (hi hg)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [← mul_sub,norm_mul,mode_norm,one_mul]

theorem slice_error (hb : Pure b) (hg : Plateau b β δ) (hd : 0 < δ) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ h > 0, ∀ ξ x : Plane,
      ‖output (mask β h) (carrier b h ξ) x - carrier b h ξ x‖ ≤ D*h^N := by
  obtain ⟨A,hA,ha⟩ := hb.exterior hd N
  obtain ⟨B,hB,hβ⟩ := β.decay 0 0
  let D := (1+B)*A
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D*massZ,mul_pos hD space_mass,?_⟩
  intro h hh ξ x
  obtain ⟨hc,hi,ht⟩ := carrier_info hb h ξ
  have he : 𝓕⁻ (𝓕 (carrier b h ξ)) = (carrier b h ξ) := hc.fourierInv_fourier_eq hi ht
  have hf := (P1S4Mask.mass hh β).1
  rw [output_eq hf hi,← congrFun he x]
  refine (inverse_difference (amplitude hf hi).1 ht x).trans ?_
  have hm (η : Plane) : ‖mask β h η * 𝓕 (carrier b h ξ) η - 𝓕 (carrier b h ξ) η‖ ≤ D*h^N * weightZ (η-ξ) := by
    by_cases hz : ‖η-ξ‖ ≤ δ/h
    · rw [hg.local_eq hh _ _ hz,sub_self,norm_zero]
      unfold weightZ
      positivity
    have hu : ‖mask β h η‖ ≤ B := by simpa [mask] using hβ ((2*π*h) • η)
    have hv : ‖𝓕 (carrier b h ξ) η‖ ≤ A*h^N*weightZ (η-ξ) := by
      rw [shifted]
      exact ha h hh _ _ (le_of_not_ge hz)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact (add_le_add (mul_le_mul hu hv (norm_nonneg _) hB.le) hv).trans_eq (by unfold D; ring)
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
    ((space_integrable.comp_sub_right ξ).const_mul (D*h^N)) (Eventually.of_forall hm)).trans ?_
  rw [integral_const_mul,integral_sub_right_eq_self,mul_right_comm D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) hD.le) (by positivity)

#print axioms inverse_difference
#print axioms slice_error
end Helmholtz.P1S4Actual
end
