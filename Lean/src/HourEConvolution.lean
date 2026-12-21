import HourEPolar

/-! Identify the pointwise multiplier on a physical pair with the same
test of the Jacobi normal operator that occurs in the stationary phase
argument. No L² representative is evaluated at a point. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Paper.Stationary.Polar (normalApply)
open MeasureTheory Set Filter Metric FourierTransform
open scoped Real
set_option maxHeartbeats 2600000

variable {s : Survey} {S : Set Medium} {a b : Medium} {F G : SpectrumE} {C R : ℝ}

theorem inverseE_convolve (hf : Integrable F) (hg : Integrable G) (x : Plane) :
    inverseE (F*𝓕 G) x = ∫ y, (𝓕⁻ F (x-y)*G y).re := by
  let U := fun y => G (y+x)
  have hu : Integrable U := hg.comp_add_right x
  have hflip : (innerₗ Plane).flip = innerₗ Plane := by
    ext u v
    exact real_inner_comm u v
  have he : (∫ y, 𝓕 F y*U y) = ∫ ξ, F ξ*𝓕 U ξ := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L:=innerₗ Plane) Real.continuous_fourierChar continuous_inner hf hu
    rw [hflip] at h
    exact h
  have h₁ : 𝓕⁻ (F*𝓕 G) x = ∫ ξ, F ξ*𝓕 U ξ := by
    rw [Real.fourierInv_eq_fourier_neg,Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards with ξ
    have hj : 𝓕 U ξ = Real.fourierChar (inner ℝ x ξ) • 𝓕 G ξ :=
      congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
        (innerₗ Plane) G x) ξ
    rw [hj,Pi.mul_apply,inner_neg_right,neg_neg,real_inner_comm ξ x,mul_smul_comm]
  have hc : Continuous (𝓕 F) := VectorFourier.fourierIntegral_continuous
    (L:=innerₗ Plane) Real.continuous_fourierChar continuous_inner hf
  have hi : Integrable (fun y => 𝓕 F y*U y) := by
    refine (hu.norm.const_mul (∫ ξ, ‖F ξ‖)).mono'
      (hc.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
        (innerₗ Plane) F y) (norm_nonneg _)
  rw [inverseE,h₁,← he]
  refine (integral_re hi).symm.trans ?_
  rw [← integral_add_right_eq_self (fun y => (𝓕⁻ F (x-y)*G y).re) x]
  apply integral_congr_ae
  filter_upwards with y
  rw [Real.fourierInv_eq_fourier_neg,show -(x-(y+x)) = y by abel] <;> rfl

def modulusE (ξ : Plane) : ℂ := ((2*π*‖ξ‖ : ℝ):ℂ)

theorem modulusE_bound (ξ : Plane) : ‖modulusE ξ‖ ≤ weight ξ := by
  rw [modulusE,Complex.norm_of_nonneg (by positivity)]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

theorem derivativeE_mass {w v : Plane → ℝ} (hw : Measurable w) (hp : ∀ ξ, 0 ≤ w ξ)
    (he : ∀ ξ, w ξ*(weight ξ)^2 = v ξ) (h : MassE F v C) :
    MassE (modulusE*F) w C := by
  have hm : Measurable (modulusE*F) :=
    (show Continuous modulusE by unfold modulusE; fun_prop).measurable.mul h.meas
  have hb (ξ : Plane) : w ξ*‖(modulusE*F) ξ‖^2 ≤ v ξ*‖F ξ‖^2 := by
    rw [Pi.mul_apply,norm_mul,mul_pow,← mul_assoc,← he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (modulusE_bound ξ) _) (hp _)) (sq_nonneg _)
  have hi := h.int.mono_nonneg (hw.mul (hm.norm.pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => mul_nonneg (hp ξ) (sq_nonneg _)) (Eventually.of_forall hb)
  exact ⟨h.pos,hm,hi,(integral_mono hi h.int hb).trans h.bound⟩

/-- Localized angular average with the spatial weight inside the
inverse multiplier. Only the half-order estimate for undifferentiated
data is required here. The higher estimate will be deduced from
the two directional derivatives after changing variables. -/
structure BackprojectionE (s : Survey) (a : Medium) (C : ℝ) (e : EndpointE s C)
    (k : MultiplierProbe s.D C) where
  spatial : InData s.b →ₗ[ℝ] SpectrumE
  integrable : ∀ g, Integrable (spatial g)
  identity : ∀ g, ∀ᵐ y ∂(volume : Measure Plane),
    spatial g y = ((k.W y*angularE s a g y:ℝ):ℂ)
  half : ∀ g, MassE (𝓕 (spatial g)) positiveE (C*‖g‖)

variable {e : EndpointE s C} {k : MultiplierProbe s.D C}

def BackprojectionE.spectral (p : BackprojectionE s a C e k) :
    InData s.b →ₗ[ℝ] SpectrumE where
  toFun g := modulusE * 𝓕 (p.spatial g)
  map_add' := by
    intro u v
    have h : 𝓕 (p.spatial u + p.spatial v) = 𝓕 (p.spatial u) + 𝓕 (p.spatial v) :=
      VectorFourier.fourierIntegral_add Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (p.integrable u) (p.integrable v)
    rw [map_add,h,mul_add]
  map_smul' := by
    intro r g
    have h : 𝓕 (r • p.spatial g) = r • 𝓕 (p.spatial g) := by
      funext ξ
      rw [Real.fourier_eq',Pi.smul_apply,Real.fourier_eq',← integral_smul]
      apply integral_congr_ae
      filter_upwards with v
      rw [Pi.smul_apply,smul_comm]
    rw [map_smul,h,mul_smul_comm] <;> rfl

def BackprojectionE.filter (p : BackprojectionE s a C e k) : FilterE s C where
  op := p.spectral
  low g := derivativeE_mass (w:=negativeE) (v:=positiveE) weight_continuous.measurable.inv
    (fun ξ => inv_nonneg.mpr (weightE_pos ξ).le)
    (fun ξ => by unfold positiveE negativeE; have h := weightE_pos ξ; field_simp) (p.half g)

theorem BackprojectionE.normal (p : BackprojectionE s a C e k) (h : DiskChangeE s a)
    (hs : s.Valid S) (ha : a ∈ S) (b : Medium) :
    ∀ᵐ y ∂(volume : Measure Plane), p.spatial (datum s a b) y =
      ((k.W y*normalApply (s.model a) (contrast a b) y:ℝ):ℂ) := by
  have hh := (ae_restrict_iff' measurableSet_ball).mp (h.normal hs ha b)
  filter_upwards [p.identity (datum s a b),hh] with y hy hu
  rw [hy]
  by_cases hz : k.W y = 0
  · simp [hz]
  rw [hu (k.supp (subset_tsupport _ hz))]

theorem BackprojectionE.probe (p : BackprojectionE s a C e k) (h : DiskChangeE s a)
    (hs : s.Valid S) (ha : a ∈ S) (b : Medium) {l : ℕ}
    (hi : Integrable (maskE l R*modulusE))
    (hk : ∀ z, k.K R z = inverseE (maskE l R*modulusE) z) (x : Plane) :
    inverseE (maskE l R*p.filter.op (datum s a b)) x = s.response a b (k.test R x) := by
  change inverseE (maskE l R*(modulusE*𝓕 (p.spatial (datum s a b)))) x = _
  rw [← mul_assoc,inverseE_convolve hi (p.integrable _)]
  unfold Survey.response
  apply integral_congr_ae
  filter_upwards [p.normal h hs ha b] with y hy
  rw [hy,MultiplierProbe.test,hk,inverseE,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

end Helmholtz.Simple.Upper
end
