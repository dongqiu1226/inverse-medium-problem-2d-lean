import Helmholtz.P1Low
import Helmholtz.Scattering

/-!
Lemma 4.7 lines 1142–1146. C. The high-frequency error is measured in
physical L². The norm on the right is the exact existing quarter norm.
-/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Low
open FourierTransform
open scoped SchwartzMap ContDiff
namespace Helmholtz.P1Quarter

local notation "Q" => Helmholtz.Scattering.MeasuredFamily.quarter
local notation "dQ" => Helmholtz.Scattering.MeasuredFamily.quarterDensity

/-- Inverse analogue of the integral representative used in P1Even. -/
theorem inverse_rep (w : Signal) (hw : Integrable (⇑w) volume) :
    ⇑(𝓕⁻ w : Signal) =ᵐ[volume] 𝓕⁻ (⇑w) := by
  have hc : Continuous (𝓕⁻ (⇑w)) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ Plane)
      Real.continuous_fourierChar continuous_inner.neg hw
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕⁻ w)).locallyIntegrable (by norm_num)) hc.locallyIntegrable ?_
  intro g gd gc
  have hg : HasCompactSupport (Complex.ofRealCLM ∘ g) := gc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let t := hg.toSchwartzMap hd
  calc
    _ = Lp.toTemperedDistribution (𝓕⁻ w) t := by simp [t]
    _ = ∫ x, (𝓕⁻ t) x • w x := by
      rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
        Lp.toTemperedDistribution_apply]
    _ = ∫ x, t x • 𝓕⁻ (⇑w) x := by
      have hf := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := -innerₗ Plane) Real.continuous_fourierChar continuous_inner.neg
        (show Integrable (t : Plane → ℂ) from t.integrable) hw
      rw [show (-innerₗ Plane).flip = -innerₗ Plane by
        ext p q
        exact congrArg Neg.neg (real_inner_comm p q)] at hf
      simp_rw [SchwartzMap.fourierInv_coe]
      exact hf
    _ = _ := by simp [t]

theorem low_sq (β : 𝓢(Plane,ℂ)) (hb : ∀ ξ, ‖β ξ‖ ≤ 1) (h ε : ℝ) (v : Signal) :
    MemLp (low β h ε v) 2 volume := by
  have hc : Continuous (fun ξ : Plane => β ((h/ε) • ξ)) :=
    β.continuous.comp (show Continuous (fun ξ : Plane => (h/ε) • ξ) by fun_prop)
  refine (Lp.memLp (𝓕 v)).mono
    (hc.aestronglyMeasurable.mul (Lp.memLp (𝓕 v)).aestronglyMeasurable) ?_
  filter_upwards with ξ
  unfold low
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb _)

/-- The coefficient 2π in dQ belongs to the angular convention. -/
theorem pointwise (β : 𝓢(Plane,ℂ)) (hb : ∀ ξ, ‖β ξ‖ ≤ 1)
    (hs : ∀ ξ, ‖ξ‖ ≤ 1 → β ξ = 1)
    {h ε : ℝ} (hh : 0 < h) (he : 0 < ε) (v : Signal) (ξ : Plane) :
    ‖(𝓕 v) ξ - low β h ε v ξ‖^2 ≤
      (2 * (h/ε)^(1/4:ℝ))^2 * dQ v ξ := by
  unfold low Helmholtz.Scattering.MeasuredFamily.quarterDensity
  by_cases hξ : ‖(h/ε) • ξ‖ ≤ 1
  · rw [hs _ hξ,one_mul,sub_self,norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  have h₁ : 1 ≤ (h/ε) * ‖ξ‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hξ
    exact le_of_not_ge hξ
  have h₂ : 1 ≤ (h/ε)^2 * (1+(2*Real.pi*‖ξ‖)^2) := by
    have hp : ‖ξ‖ ≤ 2*Real.pi*‖ξ‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
    have H := one_le_pow₀ (n:=2) h₁
    rw [mul_pow] at H
    exact H.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hp 2).trans (le_add_of_nonneg_left one_pos.le))
      (by positivity))
  have h₃ := Real.one_le_rpow h₂ (show 0 ≤ (1/4:ℝ) by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity),
    mul_comm ((2:ℕ):ℝ),Real.rpow_mul_natCast (by positivity)] at h₃
  have h₄ := (norm_sub_le ((𝓕 v) ξ) (β ((h/ε) • ξ) * (𝓕 v) ξ))
  rw [norm_mul] at h₄
  have h₅ := h₄.trans (show _ ≤ 2*‖(𝓕 v) ξ‖ by
    linarith only [mul_le_of_le_one_left (norm_nonneg ((𝓕 v) ξ)) (hb ((h/ε) • ξ))])
  refine (pow_le_pow_left₀ (norm_nonneg _) h₅ 2).trans ?_
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖(𝓕 v) ξ‖)]

theorem spectral_bound (β : 𝓢(Plane,ℂ)) (hb : ∀ ξ, ‖β ξ‖ ≤ 1)
    (hs : ∀ ξ, ‖ξ‖ ≤ 1 → β ξ = 1)
    {h ε : ℝ} (hh : 0 < h) (he : 0 < ε) (v : Signal)
    (hq : Integrable (dQ v)) :
    let u := (low_sq β hb h ε v).toLp (low β h ε v)
    ‖v - 𝓕⁻ u‖ ≤ 2 * (h/ε)^(1/4:ℝ) * Q v := by
  intro u
  rw [← Lp.norm_fourier_eq, show 𝓕 (v - 𝓕⁻ u) = 𝓕 v - 𝓕 (𝓕⁻ u) from
    map_sub (Lp.fourierTransformₗᵢ Plane ℂ) v (𝓕⁻ u), fourier_fourierInv_eq]
  have hn : 0 ≤ ∫ ξ, dQ v ξ :=
    integral_nonneg fun _ => by unfold Helmholtz.Scattering.MeasuredFamily.quarterDensity; positivity
  unfold Helmholtz.Scattering.MeasuredFamily.quarter
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [signal_energy,mul_pow,Real.sq_sqrt hn,← integral_const_mul]
  refine integral_mono_ae (Lp.memLp (𝓕 v-u)).norm.integrable_sq (hq.const_mul _) ?_
  filter_upwards [Lp.coeFn_sub (𝓕 v) u,(low_sq β hb h ε v).coeFn_toLp] with ξ hsub hu
  change u ξ = low β h ε v ξ at hu
  rw [hsub,Pi.sub_apply,hu]
  exact pointwise β hb hs hh he v ξ

/-- The estimate with θ in physical space. Both θ and the low multiplier
are tied to the actual pointwise representations. -/
theorem physical_bound (β : 𝓢(Plane,ℂ)) (hb : ∀ ξ, ‖β ξ‖ ≤ 1)
    (hs : ∀ ξ, ‖ξ‖ ≤ 1 → β ξ = 1)
    {h ε : ℝ} (hh : 0 < h) (he : 0 < ε) (v : Signal)
    (hq : Integrable (dQ v)) (θ : Plane → ℂ) (hm : Measurable θ)
    (ht : ∀ x, ‖θ x‖ ≤ 1) (hθ : ∀ᵐ x ∂volume, v x ≠ 0 → θ x = 1) :
    ∃ w : Signal, (∀ᵐ x ∂volume, w x = v x - θ x * 𝓕⁻ (low β h ε v) x) ∧
      ‖w‖ ≤ 2 * (h/ε)^(1/4:ℝ) * Q v := by
  let u := (low_sq β hb h ε v).toLp (low β h ε v)
  have hu : ⇑u =ᵐ[volume] low β h ε v := (low_sq β hb h ε v).coeFn_toLp
  have hi : Integrable (⇑u) := (low_bound β hh he v).1.congr hu.symm
  have hr : ⇑(𝓕⁻ u : Signal) =ᵐ[volume] 𝓕⁻ (low β h ε v) := by
    filter_upwards [inverse_rep u hi] with x hx
    rw [hx,Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
    exact Real.fourier_congr_ae hu _
  let r := v - 𝓕⁻ u
  let W := fun x => θ x * r x
  have hdom : ∀ᵐ x ∂volume, ‖W x‖ ≤ ‖r x‖ := by
    filter_upwards with x
    unfold W
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht x)
  have hl : MemLp W 2 volume :=
    (Lp.memLp r).mono (hm.aestronglyMeasurable.mul (Lp.memLp r).aestronglyMeasurable) hdom
  refine ⟨hl.toLp W,?_,?_⟩
  · filter_upwards [hl.coeFn_toLp, Lp.coeFn_sub v (𝓕⁻ u),hr,hθ] with x hx hy hz hθx
    rw [hx]
    unfold W r
    rw [hy,Pi.sub_apply,hz,mul_sub]
    by_cases hv : v x = 0
    · simp [hv]
    rw [hθx hv,one_mul]
  · have hn : ∀ᵐ x ∂volume, ‖hl.toLp W x‖ ≤ ‖r x‖ := by
      filter_upwards [hl.coeFn_toLp,hdom] with x hx hy
      rwa [hx]
    exact (Lp.norm_le_norm_of_ae_le hn).trans (spectral_bound β hb hs hh he v hq)

#print axioms spectral_bound
#print axioms physical_bound

#print axioms inverse_rep
#print axioms low_sq
#print axioms pointwise
end Helmholtz.P1Quarter
end

