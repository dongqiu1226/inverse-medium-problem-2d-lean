import InxRoom

/-!
The spectral test vector for every angular L² density in Cut.Jump.
Passing from the unweighted plane-wave integral to normalized synthesis
divides the test vector by 2π and its energy by 4π².
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide.Regional
open Helmholtz.AngularHS Helmholtz.Concentration Helmholtz.Radial
open Helmholtz.Instability.FirstBorn.Kernels

variable {μ : Measure Plane} [IsFiniteMeasure μ]

theorem room_product {g : Plane → ℂ} (hm : Measurable g) (hg : Integrable g μ)
    {f : ℝ → ℂ} (hf : Measurable f) (hi : Integrable f arc) (k : ℝ) :
    Integrable (fun p : ℝ × Plane =>
      conj (g p.2) * (incidentPlane k p.2 p.1 * f p.1)) (arc.prod μ) := by
  have hh : Integrable (fun p : ℝ × Plane ↦ ‖g p.2‖ * ‖f p.1‖) (arc.prod μ) := by
    have he : Measurable (fun p : ℝ × Plane ↦ ‖g p.2‖ * ‖f p.1‖) :=
      (hm.norm.comp measurable_snd).mul (hf.norm.comp measurable_fst)
    rw [integrable_prod_iff he.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t ↦ hg.norm.mul_const ‖f t‖,?_⟩
    have h₁ : (fun t ↦ ∫ x, ‖‖g x‖ * ‖f t‖‖ ∂μ) =
        fun t ↦ (∫ x, ‖g x‖ ∂μ) * ‖f t‖ := by
      funext t
      simp_rw [norm_mul,norm_norm,integral_mul_const]
    rw [h₁]
    exact hi.norm.const_mul _
  have hc : Measurable (fun p : ℝ × Plane =>
      conj (g p.2) * (incidentPlane k p.2 p.1 * f p.1)) := by
    unfold incidentPlane projection turn
    fun_prop
  refine hh.mono' hc.aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_mul,Complex.norm_conj,norm_mul,plane_norm,one_mul]

theorem room_pairing {k : ℝ} (x y : Field μ)
    {f : ℝ → ℂ} (hf : Measurable f) (hi : Integrable f arc)
    (hy : ∀ᵐ z ∂μ, y z = ∫ t, incidentPlane k z t * f t ∂arc) :
    inner ℂ x y = ∫ t, conj (couple (outgoing μ k t) x) * f t ∂arc := by
  let g := (Lp.aestronglyMeasurable x).mk x
  have hm : Measurable g := (Lp.aestronglyMeasurable x).stronglyMeasurable_mk.measurable
  have he : (fun z ↦ x z) =ᵐ[μ] g := (Lp.aestronglyMeasurable x).ae_eq_mk
  have hg : Integrable g μ := ((Lp.memLp x).integrable (by norm_num)).congr he
  have hs := room_product hm hg hf hi k
  calc
    _ = ∫ z, (∫ t, conj (g z) * (incidentPlane k z t * f t) ∂arc) ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hy,he] with z hyz hx
      rw [complex_pair,hx,hyz,integral_const_mul]
    _ = ∫ t, (∫ z, conj (g z) * (incidentPlane k z t * f t) ∂μ) ∂arc :=
      (integral_integral_swap hs).symm
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards with t
      rw [pair_spectrum,← integral_conj,← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [he] with z hx
      simp [hx]
      <;> ring


theorem room_spectrum {k r : ℝ} (hk : 0 < k) (hz : ∀ᵐ z ∂μ, ‖z‖ ≤ r)
    {G : EndField μ} (h : FreeFlux k G) (x : Field μ) :
    ∃ b : Lp ℂ 2 arc,
      (∀ᵐ t ∂arc, b t = couple (outgoing μ k t) x / ((2*π:ℝ):ℂ)) ∧
      π * ‖b‖^2 = 2 * (inner ℂ x (G x)).im := by
  let f (t : ℝ) := couple (outgoing μ k t) x
  let u (t : ℝ) := f t / ((2*π:ℝ):ℂ)
  have hc : Continuous u := (spectral_continuous hk hz x).div_const _
  have hm : MemLp u 2 arc := by
    refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
    exact ((hc.norm.pow 2).integrableOn_Icc (a := 0) (b := 2*π)).mono_set Ioc_subset_Icc_self
  let b := hm.toLp _
  have hb : ∀ᵐ t ∂arc, b t = u t := hm.coeFn_toLp
  have he : ‖b‖^2 = ∫ t, ‖b t‖^2 ∂arc := by
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable b)).mp
      (Lp.memLp b)
    have ht : ((∫ t, ‖b t‖^2 ∂arc : ℝ):ℂ) = ∫ t, ((‖b t‖^2:ℝ):ℂ) ∂arc := by
      first
      | exact (Complex.ofRealCLM.integral_comp_comm hi).symm
      | exact Complex.ofRealCLM.integral_comp_comm hi
    apply Complex.ofReal_injective
    rw [ht,norm_sq_as_inner,MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ (norm_sq_as_inner (b t)).symm)
  have hh : ‖b‖^2 = (∫ t, ‖f t‖^2 ∂arc) / (2*π)^2 := by
    rw [he,← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hb] with t ht
    rw [ht]; unfold u; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),div_pow]
  have hf : (∫ t, ‖f t‖^2 ∂arc) = 8*π*(inner ℂ x (G x)).im := h x
  refine ⟨b,hb,?_⟩
  rw [hh,hf]
  have hπ := Real.pi_pos
  field_simp
  <;> ring

theorem witness_pair {k : ℝ} (x y : Field μ)
    {b : Lp ℂ 2 arc}
    (hb : ∀ᵐ t ∂arc, b t = couple (outgoing μ k t) x / ((2*π:ℝ):ℂ))
    (g : Lp ℂ 2 arc)
    (hy : ∀ᵐ z ∂μ, y z = (∫ t, incidentPlane k z t * g t ∂arc) / ((2*π:ℝ):ℂ)) :
    inner ℂ x y = inner ℂ b g := by
  let f := (Lp.aestronglyMeasurable g).mk g
  have hm : Measurable f := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have he : (fun t ↦ g t) =ᵐ[arc] f := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hi : Integrable f arc := ((Lp.memLp g).integrable (by norm_num)).congr he
  have h : ∀ᵐ z ∂μ, y z = ∫ t, incidentPlane k z t * (f t / ((2*π:ℝ):ℂ)) ∂arc := by
    filter_upwards [hy] with z hz
    rw [hz,← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [he] with t ht
    rw [ht,mul_div_assoc]
  rw [room_pairing x y (hm.div_const _) (hi.div_const _) h,MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [he,hb] with t ht ht'
  rw [RCLike.inner_apply,ht,ht',map_div₀,Complex.conj_ofReal]
  ring

#print axioms room_product
#print axioms room_pairing
#print axioms room_spectrum
#print axioms witness_pair

end Helmholtz.Optimality.AngularParity.Disk.Wide.Regional
end
