import GeStationaryDisk

/-!
Lemma 5.7, lines 1769 and 1905–1909. Classification C.
Row integrability of the Jacobi kernels follows from their actual
distance lower bound and the radial integral on the larger disk.
No a priori bound on an abstract normal operator is needed.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R c : ℝ} {F : Optics}

theorem riesz_rows (hr : 1 < R) {K : RayForms.Kernel} (hm : Measurable (Function.uncurry K))
    {B C : ℝ} (hb : 0 ≤ B)
    (hu : ∀ x ∈ ball (0:Plane) R,
      IntegrableOn (fun z ↦ ‖x-z‖⁻¹) (ball (0:Plane) R) ∧
      (∫ z in ball (0:Plane) R, ‖x-z‖⁻¹) ≤ C)
    (hk : ∀ x ∈ D, ∀ z ∈ D, x ≠ z → |K x z| ≤ B*‖x-z‖⁻¹) :
    Rows K (B*C) := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) measurableSet_ball]
    with x hx
  obtain ⟨hi,hc⟩ := hu _ (disk_subset hr hx)
  have hj : Integrable (fun z ↦ ‖x-z‖⁻¹) area := hi.mono_set (disk_subset hr)
  have hd : (∫ z, ‖x-z‖⁻¹ ∂area) ≤ C := by
    refine (setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall (disk_subset hr))).trans hc
    exact Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _)
  have hh : ∀ᵐ z ∂area, |K x z| ≤ B*‖x-z‖⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_ball,Measure.ae_ne area x] with z hz he
    exact hk x hx z hz he.symm
  have hmx : Measurable (K x) := hm.comp (measurable_const.prodMk measurable_id)
  have ht : Integrable (K x) area := (hj.const_mul B).mono' hmx.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hh)
  refine ⟨ht,(integral_mono_ae ht.abs (hj.const_mul B) hh).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hd hb

theorem radial_rows (hr : 1 < R) (h : Geometry F R c) (v : Contrast) :
    ∀ᵐ x ∂area, Integrable (fun y ↦ source v y / F.jacobi (x,y)) volume := by
  obtain ⟨C,hc,he⟩ := Helmholtz.Paper.Schur.radial_schur hr
  have hu := fun x hx ↦ (he 1 le_rfl x hx).2.2
  have hm : Measurable (Function.uncurry (normal (spreading F))) :=
    measurable_const.div h.2.2.1
  have hp := h.1
  have hb : 0 ≤ 2/c := by positivity
  have hk (x : Plane) (hx : x ∈ D) (z : Plane) (hz : z ∈ D) (hne : x ≠ z) :
      |normal (spreading F) x z| ≤ 2/c*‖x-z‖⁻¹ := by
    have hd : Distinct R (x,z) := ⟨disk_subset hr hx,disk_subset hr hz,hne⟩
    have hj := (h.2.2.2.2 _ hd).1
    have ho := (mul_pos hp hd.gap).trans_le hj
    change |2/F.jacobi (x,z)| ≤ 2/c*(gapRadius (x,z))⁻¹
    rw [abs_of_pos (by positivity),← div_eq_mul_inv,div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hp hd.gap) hj
  have hf : Rows (flipK (normal (spreading F))) (2/c*C) := by
    apply riesz_rows hr (K := flipK (normal (spreading F)))
      (hm.comp (f := Prod.swap) measurable_swap) hb hu
    intro x hx z hz hn
    rw [norm_sub_rev]
    exact hk z hz x hx hn.symm
  exact radial_integrable (j := spreading F)
    ⟨mul_nonneg hb hc.le,hm,riesz_rows hr hm hb hu hk,hf⟩ v

#print axioms riesz_rows
#print axioms radial_rows
end Helmholtz.Paper.Stationary.Polar
end
