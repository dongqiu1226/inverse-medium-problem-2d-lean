import WFC1NextArea

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff ENNReal
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits

variable {M : Model ℂ} {«λ₀» : ℝ} {D : Set ℂ} {f : ℂ → Triple}
    {μ : Measure Triple} {X : Type*} [MeasurableSpace X] {ν : Measure X}

theorem energy (v : Waves ν) : ‖v‖^2 = ∫ x, ‖v x‖^2 ∂ν := by
  simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜:=ℝ) v v)

theorem square_integrable (v : Waves ν) : Integrable (fun x => ‖v x‖^2) ν :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)

theorem cast_int {g : X → ℝ} : Integrable (fun x => (g x:ℂ)) ν ↔ Integrable g ν := by
  constructor
  · intro h
    simpa using h.re
  intro h
  exact Complex.ofRealCLM.integrable_comp h

namespace Transfer
variable (p : Transfer μ M «λ₀» D f)
include p

theorem real_change (φ : Triple → ℝ) (hm : Measurable φ) :
    (IntegrableOn φ (f '' D) μ ↔ IntegrableOn
      (fun x => scaleSq M «λ₀» x * φ (place f x)) (patch D) area) ∧
    (∫ z in f '' D, φ z ∂μ) =
      ∫ x in patch D, scaleSq M «λ₀» x * φ (place f x) ∂area := by
  have h := p.test (fun z => (φ z:ℂ)) (Complex.continuous_ofReal.measurable.comp hm)
  simp only [← Complex.ofReal_mul] at h
  refine ⟨?_,Complex.ofReal_injective ?_⟩
  · unfold IntegrableOn at *
    exact cast_int.symm.trans (h.1.trans cast_int)
  simpa only [integral_complex_ofReal] using h.2

theorem bounds (x : Disk) : 0 < «λ₀»^2/2 ∧ «λ₀»^2/2 ≤ scaleSq M «λ₀» x ∧ scaleSq M «λ₀» x ≤ «λ₀»^2 :=
  scale_bounds p.round p.bg x

theorem position : Measurable (place f) :=
  (p.round.smooth.continuous.comp coordinates.continuous).measurable

theorem pull_null {g k : Triple → ℂ} (hg : Measurable g) (hk : Measurable k) (he : g =ᵐ[μ] k) :
    ∀ᵐ x ∂area, x ∈ patch D → g (place f x) = k (place f x) := by
  let φ := fun z => ‖g z - k z‖^2
  have hz : φ =ᵐ[μ.restrict (f '' D)] 0 := by
    filter_upwards [ae_restrict_of_ae he] with z h
    simp [φ,h]
  obtain ⟨hi,heq⟩ := p.real_change φ ((hg.sub hk).norm.pow_const 2)
  have h₀ := hi.mp (integrable_zero _ _ _ |>.congr hz.symm)
  have hpos : ∀ᵐ x ∂area.restrict (patch D), 0 ≤ scaleSq M «λ₀» x * φ (place f x) :=
    Eventually.of_forall fun x => mul_nonneg ((p.bounds x).1.le.trans (p.bounds x).2.1) (sq_nonneg _)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hpos h₀).mp
    (heq.symm.trans ((integral_congr_ae hz).trans (by simp)))
  rw [← ae_restrict_iff' (patch_meas p.round)]
  filter_upwards [hzero] with x hx
  have hp := (p.bounds x).1.trans_le (p.bounds x).2.1
  have hu : φ (place f x) = 0 := (mul_eq_zero.mp hx).resolve_left hp.ne'
  simpa [φ,sub_eq_zero] using hu

theorem send_null {g k : Disk → ℂ} (hg : Measurable g) (hk : Measurable k)
    (he : g =ᵐ[area] k) :
    ∀ᵐ y ∂μ, y ∈ f '' D → g (p.inv y) = k (p.inv y) := by
  let φ := fun y => ‖g (p.inv y) - k (p.inv y)‖^2
  obtain ⟨hi,heq⟩ := p.real_change φ (((hg.comp p.meas).sub (hk.comp p.meas)).norm.pow_const 2)
  have hz : (fun x => scaleSq M «λ₀» x * φ (place f x)) =ᵐ[area.restrict (patch D)] 0 := by
    filter_upwards [ae_restrict_mem (patch_meas p.round),ae_restrict_of_ae he] with x hx h
    simp [φ,p.cancel x hx,h]
  have h₀ := hi.mpr (integrable_zero _ _ _ |>.congr hz.symm)
  have hp : ∀ᵐ y ∂μ.restrict (f '' D), 0 ≤ φ y := Eventually.of_forall fun y => sq_nonneg _
  have hz' := (integral_eq_zero_iff_of_nonneg_ae hp h₀).mp
    (heq.trans ((integral_congr_ae hz).trans (by simp)))
  rw [← ae_restrict_iff' p.image]
  filter_upwards [hz'] with y hy
  simpa [φ,sub_eq_zero] using hy
end Transfer
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
