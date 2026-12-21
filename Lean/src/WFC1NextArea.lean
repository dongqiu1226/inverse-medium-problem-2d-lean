import HourFResolution
import HourFReadout

/- Section 6, the unit sphere and the metric of radius 1/λ.
The target area in this file is *unit* area. Keeping the Jacobian
here avoids applying a half-density normalization twice. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff ENNReal
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere

def patch (D : Set ℂ) := coordinates ⁻¹' D

def place (f : ℂ → Triple) (x : Disk) := f (coordinates x)

def scaleSq (M : Model ℂ) («λ₀» : ℝ) (x : Disk) : ℝ :=
  «λ₀»^2 * (1 + M.r (coordinates x))

def tangent (f : ℂ → Triple) (z : ℂ) (u v : ℝ) :=
  deriv (fun t : ℝ => f (z + t • (⟨u,v⟩ : ℂ))) 0

def mixedMetric (f : ℂ → Triple) (z : ℂ) : ℝ :=
  (len2 (tangent f z 1 1) - len2 (tangent f z 1 0) - len2 (tangent f z 0 1))/2

def jacobian (f : ℂ → Triple) (z : ℂ) :=
  Real.sqrt (len2 (tangent f z 1 0) * len2 (tangent f z 0 1) - mixedMetric f z ^ 2)

variable {M : Model ℂ} {«λ₀» : ℝ} {D : Set ℂ} {f : ℂ → Triple}
    {μ : Measure Triple}

theorem metric_value (h : IsRound M «λ₀» D f) {z : ℂ} (hz : z ∈ D) (u v : ℝ) :
    len2 (tangent f z u v) = «λ₀»^2*(1+M.r z)*(u^2+v^2) := by
  obtain ⟨V,hv,he⟩ := h.metric z hz u v
  rw [tangent,hv.deriv,he]

theorem metric_mixed (h : IsRound M «λ₀» D f) {z : ℂ} (hz : z ∈ D) :
    mixedMetric f z = 0 := by
  rw [mixedMetric,metric_value h hz,metric_value h hz,metric_value h hz]
  ring

theorem jacobian_value (h : IsRound M «λ₀» D f) (bg : M.Background)
    {z : ℂ} (hz : z ∈ D) : jacobian f z = «λ₀»^2*(1+M.r z) := by
  have hn := index_pos bg z
  rw [jacobian,metric_mixed h hz,metric_value h hz,metric_value h hz]
  convert Real.sqrt_sq (show 0 ≤ «λ₀»^2*(1+M.r z) by positivity) using 2
  ring

theorem scale_bounds (h : IsRound M «λ₀» D f) (bg : M.Background) (x : Disk) :
    0 < «λ₀»^2/2 ∧ «λ₀»^2/2 ≤ scaleSq M «λ₀» x ∧ scaleSq M «λ₀» x ≤ «λ₀»^2 := by
  have hp := h.positive
  have hu := bg.range (coordinates x)
  unfold scaleSq
  refine ⟨by positivity,?_,mul_le_of_le_one_right (sq_nonneg _) hu.2⟩
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hu.1.le (sq_nonneg _)

theorem scale_cont (M : Model ℂ) («λ₀» : ℝ) : Continuous (scaleSq M «λ₀») :=
  continuous_const.mul (continuous_const.add (M.sr.continuous.comp coordinates.continuous))

theorem patch_meas (h : IsRound M «λ₀» D f) : MeasurableSet (patch D) :=
  coordinates.continuous.measurable h.region.measurableSet

theorem disk_image (hd : D ⊆ Metric.closedBall (0:ℂ) 2) (f : ℂ → Triple) :
    place f '' patch D = f '' D := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨coordinates x,hx,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    have hm := Metric.closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 4) (hd hz)
    exact ⟨⟨z,hm⟩,hz,rfl⟩

/-- Scalar injective area formula in the coordinates of the fixed disk.
The test can be any measurable complex function. No operator, Helmholtz
coefficient, frequency, half-turn or symbol occurs here. The measurable
inverse is required only on the image. -/
structure AreaFormula (μ : Measure Triple) : Prop where
  change : ∀ (D : Set ℂ) (f : ℂ → Triple), IsOpen D →
    D ⊆ Metric.closedBall (0:ℂ) 2 → ContDiff ℝ ∞ f →
    (∀ z ∈ D, len2 (f z) = 1) → InjOn f D →
    (∀ z ∈ D, 0 < jacobian f z) →
    MeasurableSet (f '' D) ∧
    (∃ q : Triple → Disk, Measurable q ∧ ∀ x ∈ patch D, q (place f x) = x) ∧
    ∀ φ : Triple → ℂ, Measurable φ →
      (IntegrableOn φ (f '' D) μ ↔ IntegrableOn
        (fun x => (jacobian f (coordinates x):ℂ) * φ (place f x)) (patch D) area) ∧
      (∫ z in f '' D, φ z ∂μ) =
        ∫ x in patch D, (jacobian f (coordinates x):ℂ)*φ (place f x) ∂area

structure Transfer (μ : Measure Triple) (M : Model ℂ) («λ₀» : ℝ)
    (D : Set ℂ) (f : ℂ → Triple) where
  bg : M.Background
  round : IsRound M «λ₀» D f
  small : D ⊆ Metric.closedBall (0:ℂ) 2
  image : MeasurableSet (f '' D)
  inv : Triple → Disk
  meas : Measurable inv
  cancel : ∀ x ∈ patch D, inv (place f x) = x
  test : ∀ φ : Triple → ℂ, Measurable φ →
    (IntegrableOn φ (f '' D) μ ↔ IntegrableOn
      (fun x => (scaleSq M «λ₀» x:ℂ)*φ (place f x)) (patch D) area) ∧
    (∫ z in f '' D, φ z ∂μ) =
      ∫ x in patch D, (scaleSq M «λ₀» x:ℂ)*φ (place f x) ∂area

theorem transfer (law : AreaFormula μ) (bg : M.Background)
    (hd : D ⊆ Metric.closedBall (0:ℂ) 2) (h : IsRound M «λ₀» D f) :
    Nonempty (Transfer μ M «λ₀» D f) := by
  have hp (z : ℂ) (hz : z ∈ D) : 0 < jacobian f z := by
    rw [jacobian_value h bg hz]
    exact mul_pos (sq_pos_of_pos h.positive) (index_pos bg _)
  obtain ⟨hm,⟨q,hq,hq'⟩,ht⟩ := law.change D f h.region hd h.smooth h.sphere h.embedding hp
  refine ⟨⟨bg,h,hd,hm,q,hq,hq',?_⟩⟩
  intro φ hφ
  have he : (fun x => (jacobian f (coordinates x):ℂ)*φ (place f x)) =ᵐ[area.restrict (patch D)]
      (fun x => (scaleSq M «λ₀» x:ℂ)*φ (place f x)) := by
    filter_upwards [ae_restrict_mem (patch_meas h)] with x hx
    rw [jacobian_value h bg (show coordinates x ∈ D from hx)]
    rfl
  exact ⟨(ht φ hφ).1.trans (integrable_congr he),(ht φ hφ).2.trans (integral_congr_ae he)⟩
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
