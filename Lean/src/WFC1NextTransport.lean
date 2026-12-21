import WFC1NextMap

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff ENNReal
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits

namespace Transfer
variable {M : Model ℂ} {«λ₀» : ℝ} {D : Set ℂ} {f : ℂ → Triple}
    {μ : Measure Triple} (p : Transfer μ M «λ₀» D f)

include p in
theorem reading : ControlledChart μ area (patch D) (place f) ((«λ₀»^2/2)⁻¹) := by
  refine ⟨patch_meas p.round,p.position,by positivity,
    fun _ _ a b he => p.pull_null a b he,?_⟩
  intro u
  have h := p.real_change (fun y => ‖u y‖^2) ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2)
  have hi := h.1.mp (square_integrable u).integrableOn
  have hn := p.round.positive
  have hpos : 0 < «λ₀»^2/2 := by positivity
  have hmaj := hi.const_mul ((«λ₀»^2/2)⁻¹)
  have he (x : Disk) : ‖u (place f x)‖^2 ≤
      («λ₀»^2/2)⁻¹ * (scaleSq M «λ₀» x * ‖u (place f x)‖^2) := by
    rw [← div_eq_inv_mul,le_div_iff₀ hpos,mul_comm]
    exact mul_le_mul_of_nonneg_right (p.bounds x).2.1 (sq_nonneg _)
  have hj := hmaj.mono_nonneg
    ((((Lp.stronglyMeasurable u).measurable.comp p.position).norm.pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall he)
  refine ⟨hj,(integral_mono_ae hj hmaj (Eventually.of_forall he)).trans ?_⟩
  rw [integral_const_mul,← h.2,energy]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (square_integrable u) (Eventually.of_forall fun _ => sq_nonneg _))
    (by positivity)

theorem writing : ControlledChart area μ (f '' D) p.inv («λ₀»^2) := by
  refine ⟨p.image,p.meas,sq_nonneg _,fun _ _ a b he => p.send_null a b he,?_⟩
  intro u
  have h := p.real_change (fun y => ‖u (p.inv y)‖^2)
    ((((Lp.stronglyMeasurable u).measurable.comp p.meas).norm).pow_const 2)
  let body := fun x => scaleSq M «λ₀» x * ‖u (p.inv (place f x))‖^2
  have hu : IntegrableOn (fun x => ‖u x‖^2) (patch D) area := (square_integrable u).integrableOn
  have hmaj := hu.const_mul («λ₀»^2)
  have he : ∀ᵐ x ∂area.restrict (patch D), body x ≤ «λ₀»^2 * ‖u x‖^2 := by
    filter_upwards [ae_restrict_mem (patch_meas p.round)] with x hx
    unfold body
    rw [p.cancel x hx]
    exact mul_le_mul_of_nonneg_right (p.bounds x).2.2 (sq_nonneg _)
  have hb : Measurable body := (scale_cont M «λ₀»).measurable.mul
    ((((Lp.stronglyMeasurable u).measurable.comp (p.meas.comp p.position)).norm).pow_const 2)
  have hp : ∀ᵐ x ∂area.restrict (patch D), 0 ≤ body x :=
    Eventually.of_forall fun x => mul_nonneg
      ((p.bounds x).1.le.trans (p.bounds x).2.1) (sq_nonneg _)
  have hi := hmaj.mono_nonneg hb.aestronglyMeasurable hp he
  refine ⟨h.1.mpr hi,h.2.trans_le ((integral_mono_ae hi hmaj he).trans ?_)⟩
  rw [integral_const_mul,energy]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (square_integrable u) (Eventually.of_forall fun _ => sq_nonneg _))
    (sq_nonneg _)

include p in
def read := p.reading.operator
include p in
def lift := p.writing.operator

theorem read_ae (u : Waves μ) :
    ⇑(p.read u) =ᵐ[area] (patch D).indicator (u ∘ place f) := p.reading.formula u

theorem lift_ae (u : Waves area) :
    ⇑(p.lift u) =ᵐ[μ] (f '' D).indicator (u ∘ p.inv) := p.writing.formula u

theorem recovery (u : Waves area) :
    ∀ᵐ x ∂area, coordinates x ∈ D → p.read (p.lift u) x = u x := by
  have he := p.pull_null (Lp.stronglyMeasurable (p.lift u)).measurable
    (((Lp.stronglyMeasurable u).measurable.comp p.meas).indicator p.image) (p.lift_ae u)
  filter_upwards [p.read_ae (p.lift u),he] with x hx hy hz
  have h : x ∈ patch D := hz
  have hi : place f x ∈ f '' D := ⟨coordinates x,hz,rfl⟩
  rw [hx,indicator_of_mem h,Function.comp_apply,hy h,indicator_of_mem hi,
    Function.comp_apply,p.cancel x h]

/- The exceptional set is first pulled through the antipodal map,
then through the chart. No pointwise choice of an L² representative
or exceptional set depending on a test point is required. -/
theorem flip {P : Waves μ →L[ℂ] Waves μ}
    (ha : ∀ u, ∀ᵐ z ∂μ, P u z = u (-z))
    (hm : MeasurePreserving (fun z : Triple => -z) μ μ)
    (τ : ℂ → ℂ) (u : Waves area) :
    ∀ᵐ x ∂area, coordinates x ∈ D → τ (coordinates x) ∈ D →
      f (τ (coordinates x)) = -f (coordinates x) →
      p.read (P (p.lift u)) x = extendDisk u (τ (coordinates x)) := by
  let H := (f '' D).indicator (u ∘ p.inv)
  have he : ⇑(p.lift u) =ᵐ[Measure.map (fun z : Triple => -z) μ] H := by
    rw [hm.map_eq]
    exact p.lift_ae u
  have hq : ⇑(P (p.lift u)) =ᵐ[μ] fun z => H (-z) := by
    filter_upwards [ha (p.lift u), ae_of_ae_map hm.measurable.aemeasurable he] with z hz hz'
    exact hz.trans hz'
  have hH : Measurable H := ((Lp.stronglyMeasurable u).measurable.comp p.meas).indicator p.image
  have hh := p.pull_null (Lp.stronglyMeasurable _).measurable (hH.comp hm.measurable) hq
  filter_upwards [p.read_ae (P (p.lift u)),hh] with x hx hx' hz ht hf
  have h : x ∈ patch D := hz
  let y : Disk := ⟨τ (coordinates x),Metric.closedBall_subset_closedBall
    (by norm_num : (2:ℝ) ≤ 4) (p.small ht)⟩
  have hy : y ∈ patch D := ht
  have hi : place f y ∈ f '' D := ⟨coordinates y,ht,rfl⟩
  rw [hx,indicator_of_mem h,Function.comp_apply,hx' h]
  change H (-place f x) = extendDisk u (coordinates y)
  rw [show -place f x = place f y from hf.symm,extend_at]
  unfold H
  rw [indicator_of_mem hi,Function.comp_apply,p.cancel y hy]
end Transfer
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
