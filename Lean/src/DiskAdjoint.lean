import PlaneJump

/-!
# Incoming and outgoing adjoints in the local disk

Class C, part of Lemma 6.3. Both operators below act on actual complex
L² columns. Integrability for the two spatial variables is proved before
reversing the integration order. The result is a statement on one column.
The passage to a Hilbert–Schmidt ideal and its right action is separate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace Helmholtz.Instability.FirstBorn.Kernels
open Helmholtz.Concentration Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Radial

theorem inverse_product :
    Integrable (fun p : Plane × Plane => ‖p.1-p.2‖⁻¹) (μ.prod μ) := by
  let f (p : Plane × Plane) := ‖p.1-p.2‖⁻¹
  have hm : Measurable f := by unfold f; fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [domain_ae] with x hx
    exact (inverse_distance hx).1
  · have hi : Measurable (fun x => ∫ y, ‖f (x,y)‖ ∂μ) :=
      hm.norm.stronglyMeasurable.integral_prod_right'.measurable
    refine (integrable_const mass).mono' hi.aestronglyMeasurable ?_
    filter_upwards [domain_ae] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine le_trans ?_ (inverse_distance hx).2
    exact le_of_eq (integral_congr_ae (Eventually.of_forall (fun y =>
      Real.norm_of_nonneg (by unfold f; positivity : 0 ≤ f (x,y)))))

theorem paired_integrable {K : ℝ → ℂ} (hm : Measurable K) {A : ℝ}
    (hb : ∀ r : ℝ, 0 ≤ r → ‖K r‖^2 ≤ A^2 * r⁻¹)
    {u v : Plane → ℂ} (hu : Measurable u) (hv : Measurable v)
    (hu₂ : Integrable (fun x => ‖u x‖^2) μ) (hv₂ : Integrable (fun x => ‖v x‖^2) μ) :
    Integrable (fun p : Plane × Plane => conj (K ‖p.1-p.2‖ * u p.2) * v p.1) (μ.prod μ) := by
  have hprod : Integrable (fun p : Plane × Plane => ‖v p.1‖^2 * ‖u p.2‖^2)
      (μ.prod μ) := by
    have hmeas : Measurable (fun p : Plane × Plane => ‖v p.1‖^2 * ‖u p.2‖^2) := by
      fun_prop
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (fun x => hu₂.const_mul (‖v x‖^2)),?_⟩
    have he (x : Plane) :
        (∫ y, ‖‖v x‖^2 * ‖u y‖^2‖ ∂μ) = ‖v x‖^2 * (∫ y, ‖u y‖^2 ∂μ) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall (fun y => Real.norm_of_nonneg (by positivity)))
    simpa only [he] using hv₂.mul_const (∫ y, ‖u y‖^2 ∂μ)
  have hc : Measurable (fun p : Plane × Plane => conj (K ‖p.1-p.2‖ * u p.2) * v p.1) := by
    fun_prop
  refine ((inverse_product.const_mul (A^2)).add hprod).mono' hc.aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_mul,Complex.norm_conj,norm_mul]
  change ‖K ‖p.1-p.2‖‖ * ‖u p.2‖ * ‖v p.1‖ ≤
    A^2 * ‖p.1-p.2‖⁻¹ + ‖v p.1‖^2 * ‖u p.2‖^2
  have hp := mul_nonneg (norm_nonneg (K ‖p.1-p.2‖))
    (mul_nonneg (norm_nonneg (u p.2)) (norm_nonneg (v p.1)))
  nlinarith [hb _ (norm_nonneg (p.1-p.2)),
    sq_nonneg (‖K ‖p.1-p.2‖‖ - ‖u p.2‖ * ‖v p.1‖)]

theorem row_congr (K : ℝ → ℂ) {u v : Plane → ℂ} (he : u =ᵐ[μ] v) (x : Plane) :
    (∫ y, K ‖x-y‖ * u y ∂μ) = ∫ y, K ‖x-y‖ * v y ∂μ :=
  integral_congr_ae (he.mono (fun y hy => congrArg (fun a => K ‖x-y‖ * a) hy))

theorem measurable_column (u : State) :
    ∃ f : Plane → ℂ, Measurable f ∧ (fun x => u x) =ᵐ[μ] f ∧
      Integrable (fun x => ‖f x‖^2) μ := by
  let f := (Lp.aestronglyMeasurable u).mk u
  have he : (fun x => u x) =ᵐ[μ] f := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  refine ⟨f,(Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable,he,hi.congr ?_⟩
  filter_upwards [he] with x hx
  rw [hx]

theorem complex_pair (x y : ℂ) : inner ℂ x y = conj x * y := by
  rw [RCLike.inner_apply]
  <;> ring

theorem kernel_adjoint {K : ℝ → ℂ} (hm : Measurable K) {A : ℝ}
    (hb : ∀ r : ℝ, 0 ≤ r → ‖K r‖^2 ≤ A^2 * r⁻¹)
    {F Fi : Operator State}
    (hF : ∀ v, ∀ᵐ x ∂μ, F v x = ∫ y, K ‖x-y‖ * v y ∂μ)
    (hi : ∀ v, ∀ᵐ x ∂μ, Fi v x = ∫ y, conj (K ‖x-y‖) * v y ∂μ)
    (u v : State) : inner ℂ (F u) v = inner ℂ u (Fi v) := by
  obtain ⟨g,hg,hu,hg₂⟩ := measurable_column u
  obtain ⟨w,hw,hv,hw₂⟩ := measurable_column v
  have hh := paired_integrable hm hb hg hw hg₂ hw₂
  let f := fun x y : Plane => conj (K ‖x-y‖ * g y) * w x
  have hswap : (∫ x, ∫ y, f x y ∂μ ∂μ) = ∫ y, ∫ x, f x y ∂μ ∂μ :=
    integral_integral_swap (f := f) hh
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  refine Eq.trans ?_ (hswap.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hF u,hv] with x hx hv'
    rw [hx,hv',complex_pair,row_congr K hu]
    unfold f
    rw [integral_mul_const,integral_conj]
  · apply integral_congr_ae
    filter_upwards [hi v,hu] with y hy hu'
    rw [hy,hu',complex_pair,row_congr (fun r => conj (K r)) hv]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold f
    rw [norm_sub_rev,map_mul]
    ring

theorem reversal {K : ℝ → ℂ} {F Fi : Operator State}
    (hF : ∀ v, ∀ᵐ x ∂μ, F v x = ∫ y, K ‖x-y‖ * v y ∂μ)
    (hi : ∀ v, ∀ᵐ x ∂μ, Fi v x = ∫ y, conj (K ‖x-y‖) * v y ∂μ)
    (u : State) : conjugateState (F u) = Fi (conjugateState u) := by
  apply Lp.ext
  filter_upwards [conjugate_point (F u),hF u,hi (conjugateState u)] with x hx hf he
  rw [hx,hf,he,← integral_conj]
  apply integral_congr_ae
  filter_upwards [conjugate_point u] with y hy
  rw [map_mul,hy]

/-- The same outgoing operator as in a previous construction can be
supplied. The incoming operator is constructed with the conjugated
kernel and the same order of magnitude. -/
theorem incoming_for_disk {H : Profile} (d : Relations H) (h : Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {k : ℝ} (hk : 0 < k) {F : Operator State}
    (hF : ∀ v, ∀ᵐ x ∂μ, F v x = ∫ y, green H k ‖x-y‖ * v y ∂μ) :
    ∃ Fi : Operator State,
      ‖Fi‖ ≤ freeC * Real.sqrt k * k ∧
      (∀ v, ∀ᵐ x ∂μ, Fi v x = ∫ y, conj (green H k ‖x-y‖) * v y ∂μ) ∧
      (∀ u v, inner ℂ (F u) v = inner ℂ u (Fi v)) ∧
      (∀ v, conjugateState (F v) = Fi (conjugateState v)) ∧
      ∀ v, ∀ᵐ z ∂μ, (F v-Fi v) z =
        ∫ t, incidentPlane k z t *
          (scale k * (∫ x, conj (incidentPlane k x t) * v x ∂μ)) ∂arc := by
  let K := fun r => conj (green H k r)
  have hg := green_measurable d k
  have hm : Measurable K := (show Continuous (fun a : ℂ => conj a) by fun_prop).measurable.comp hg
  have hs : 0 ≤ strength k := by unfold strength; positivity
  have hb (r : ℝ) (hr : 0 ≤ r) : ‖K r‖^2 ≤ strength k ^ 2 * r⁻¹ := by
    rw [show K r = conj (green H k r) from rfl,Complex.norm_conj]
    exact green_bound h hk hr
  obtain ⟨Fi,hrep,hsize⟩ := radial_operator hm hs hb
  have hi (v : State) : ∀ᵐ x ∂μ, Fi v x = ∫ y, conj (green H k ‖x-y‖) * v y ∂μ := hrep v
  refine ⟨Fi,hsize.trans_eq (by unfold freeC strength; ring),hi,
    kernel_adjoint hg (A := strength k) (fun _ hr => green_bound h hk hr) hF hi,
    reversal hF hi,?_⟩
  intro v
  filter_upwards [domain_ae,Lp.coeFn_sub (F v) (Fi v),hF v,hi v] with z hz he hf hi'
  rw [he,Pi.sub_apply,hf,hi']
  exact disk_l2_jump d h hRe hk z hz v

#print axioms inverse_product
#print axioms paired_integrable
#print axioms row_congr
#print axioms measurable_column
#print axioms complex_pair
#print axioms kernel_adjoint
#print axioms reversal
#print axioms incoming_for_disk

end Helmholtz.Instability.FirstBorn.Kernels
end
