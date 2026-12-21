import WFC1NextTransport
import HourFKinetic

/- Scalar harmonics are normalized on the unit sphere. Their local
representatives as functionals on L²(n dx) include λ². -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open InnerProductSpace Laplacian
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere

variable {M : Model ℂ} {«λ₀» : ℝ} {D : Set ℂ} {f : ℂ → Triple}
    {μ : Measure Triple} {j : ℕ}

def IsConformal (f : ℂ → Triple) (D : Set ℂ) :=
  ∀ z ∈ D, 0 < jacobian f z ∧ ∀ u v : ℝ,
    len2 (tangent f z u v) = jacobian f z*(u^2+v^2)

theorem conformal (bg : M.Background) (h : IsRound M «λ₀» D f) : IsConformal f D := by
  intro z hz
  rw [jacobian_value h bg hz]
  exact ⟨mul_pos (sq_pos_of_pos h.positive) (index_pos bg _),metric_value h hz⟩

/-- Normalization of the unit-sphere eigenvalue equation in an arbitrary
conformal chart. The amplitude is a global smooth extension, as provided
by a homogeneous harmonic polynomial in three variables. -/
structure Harmonic (j : ℕ) (Y : Triple → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ Y
  equation : ∀ (f : ℂ → Triple) (D : Set ℂ), IsOpen D → ContDiff ℝ ∞ f →
    InjOn f D → (∀ z ∈ D, len2 (f z) = 1) → IsConformal f D →
    ∀ z ∈ D, -(Δ (Y ∘ f) z) =
      (((j:ℝ)*((j:ℝ)+1)*jacobian f z:ℝ):ℂ)*Y (f z)

theorem scalar_diff (c e : ℂ) {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) :
    diff e (fun x => c*u x) = fun x => c*diff e u x := by
  change diff e ((fun _ : ℂ => c)*u) = _
  rw [diff_mul e contDiff_const hu]
  funext x
  simp [diff]

theorem scalar_lap (c : ℂ) {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) (x : ℂ) :
    Δ (fun z => c*u z) x = c*Δ u x := by
  rw [lap_sides (contDiff_const.mul hu),lap_sides hu,scalar_diff c 1 hu,
    scalar_diff c Complex.I hu,scalar_diff c 1 (diff_smooth 1 hu),
    scalar_diff c Complex.I (diff_smooth Complex.I hu),mul_add]

namespace Transfer
variable (p : Transfer μ M «λ₀» D f) {Y : Triple → ℂ}

def testFunction (hY : Harmonic j Y) (p : Transfer μ M «λ₀» D f) : SmoothPlane :=
  ⟨⟨fun z => ((«λ₀»^2:ℝ):ℂ)*Y (f z),
    continuous_const.mul (hY.smooth.continuous.comp p.round.smooth.continuous)⟩,
    contDiff_const.mul (hY.smooth.comp p.round.smooth)⟩

theorem harmonic (hY : Harmonic j Y) :
    HarmonicTest M D «λ₀» j (testFunction hY p) := by
  intro z hz
  have h := hY.equation f D p.round.region p.round.smooth p.round.embedding
    p.round.sphere (conformal p.bg p.round) z hz
  rw [jacobian_value p.round p.bg hz] at h
  change -(Δ (fun z => ((«λ₀»^2:ℝ):ℂ)*(Y ∘ f) z) z) =
    (eigenLap «λ₀» j:ℂ)*((1 + M.r z:ℝ):ℂ)*(((«λ₀»^2:ℝ):ℂ)*Y (f z))
  rw [scalar_lap _ (hY.smooth.comp p.round.smooth),← mul_neg,h,eigenLap]
  push_cast
  ring

theorem test_integral (hY : Harmonic j Y) {v : Waves area} (hv : Confined D v) :
    (∫ z, conj (Y z)*p.lift v z ∂μ) =
      inner ℂ (projectSmooth (testFunction hY p)) (spatial (refractive M) v) := by
  let φ := fun z => conj (Y z)*v (p.inv z)
  have hm : Measurable φ := (Complex.continuous_conj.comp hY.smooth.continuous).measurable.mul
    ((Lp.stronglyMeasurable v).measurable.comp p.meas)
  have h₁ : (∫ z, conj (Y z)*p.lift v z ∂μ) = ∫ z in f '' D, φ z ∂μ := by
    rw [← integral_indicator p.image]
    apply integral_congr_ae
    filter_upwards [p.lift_ae v] with z hz
    by_cases h : z ∈ f '' D <;> simp [hz,h,φ]
  rw [h₁,(p.test φ hm).2,← integral_indicator (patch_meas p.round),L2.inner_def]
  obtain ⟨K,_,hk,hv'⟩ := hv
  apply integral_congr_ae
  filter_upwards [hv',pointwise_ae area (value (refractive M)) v,
    embed_ae area ((testFunction hY p).val.comp coordinates)] with x hx hw ht
  change _ = inner ℂ (embed area ((testFunction hY p).val.comp coordinates) x)
    (pointwise area (value (refractive M)) v x)
  rw [hw,ht,RCLike.inner_apply]
  by_cases hu : x ∈ patch D
  · rw [indicator_of_mem hu]
    have hcancel : p.inv (f (coordinates x)) = x := p.cancel x hu
    simp only [φ,hcancel,scaleSq,place,value,refractive,testFunction,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  rw [indicator_of_notMem hu,hx (fun h => hu (hk h)),mul_zero]
  simp
end Transfer
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
