import Mathlib
import Helmholtz.ShellEnergy

/-!
# Conditional Theorem 1.1 from spectral integrals

The inequalities for the actual disk integrals are kept separate from
the still-needed PDE estimates. In particular the final optimization is
performed after the low-frequency L¹ estimate is derived from the shell
integrals and the negative Sobolev norm.
-/
noncomputable section
namespace Helmholtz.Nontrapping
open MeasureTheory Finset Metric Helmholtz.Continuation

theorem mass_integrable {f : ℂ → ℂ} (hf : Continuous f) (R : ℝ) :
    IntegrableOn (fun x => ‖f x‖) (closedBall (0:ℂ) R) :=
  hf.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- Cauchy–Schwarz on a subset of a disk using the exact disk volume.
The positive majorant A avoids division by the measure of the subset. -/
theorem disk_cauchy {f : ℂ → ℂ} (hf : Continuous f) {S : Set ℂ} {R : ℝ}
    (hr : 0 < R) (hsub : S ⊆ closedBall (0:ℂ) R) :
    (∫ x in S, ‖f x‖) ^ 2 ≤ R ^ 2 * Real.pi * ∫ x in S, density f x := by
  let A := R ^ 2 * Real.pi
  let t := ∫ x in S, ‖f x‖
  have ha : 0 < A := by unfold A; positivity
  have hvol : volume.real (closedBall (0:ℂ) R) = A := by
    unfold A
    rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le] <;> simp
  have hb : volume.real S ≤ A :=
    (measureReal_mono hsub (isCompact_closedBall _ _).measure_ne_top).trans_eq hvol
  have h1 := ((mass_integrable hf R).mono_set hsub).integrable
  have h2 := ((density_integrable hf R).mono_set hsub).integrable
  have hc : IntegrableOn (fun _ : ℂ => t ^ 2) S :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub
  have hi :
      (∫ x in S, (2 * A * t) * ‖f x‖) ≤ ∫ x in S, A ^ 2 * density f x + t ^ 2 := by
    refine integral_mono (h1.const_mul _) ((h2.const_mul _).add hc.integrable) ?_
    intro x
    change 2 * A * t * ‖f x‖ ≤ A ^ 2 * ‖f x‖ ^ 2 + t ^ 2
    nlinarith only [sq_nonneg (A * ‖f x‖ - t)]
  rw [integral_add (h2.const_mul _) hc.integrable, integral_const_mul,
    integral_const_mul, setIntegral_const, smul_eq_mul] at hi
  change 2 * A * t * t ≤ _ at hi
  change t ^ 2 ≤ A * ∫ x in S, density f x
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [hi, mul_le_mul_of_nonneg_right hb (sq_nonneg t)]

/-- The Bernstein factor 2^j (lines 1417–1419). -/
theorem shell_mass {f : ℂ → ℂ} (hf : Continuous f) (j : ℕ) :
    (∫ x in shellSet j, ‖f x‖) ≤ 2 * Real.sqrt Real.pi * ((2:ℝ)^j * shellNorm f j) := by
  have hs := disk_cauchy hf (show 0 < (2:ℝ)^(j+1) by positivity)
    (shell_in_ball (j := j) le_rfl)
  have hn : 0 ≤ (∫ x in shellSet j, ‖f x‖) := integral_nonneg fun _ => norm_nonneg _
  have hF : 0 ≤ shellNorm f j := Real.sqrt_nonneg _
  apply (sq_le_sq₀ hn (by positivity)).mp
  refine hs.trans_eq ?_
  rw [pow_succ (2:ℝ) j, mul_pow (2 * Real.sqrt Real.pi),
    mul_pow (2:ℝ) (Real.sqrt Real.pi), Real.sq_sqrt Real.pi_pos.le,
    mul_pow ((2:ℝ)^j) (shellNorm f j), shell_energy]
  ring

theorem unit_mass {f : ℂ → ℂ} (hf : Continuous f) (hi : Integrable (negativeDensity f)) :
    (∫ x in ball (0:ℂ) 1, ‖f x‖) ≤ 2 * Real.sqrt Real.pi * negativeNorm f := by
  have hs := disk_cauchy hf (show (0:ℝ) < 1 by norm_num) Metric.ball_subset_closedBall
  have hn : 0 ≤ (∫ x in ball (0:ℂ) 1, ‖f x‖) := integral_nonneg fun _ => norm_nonneg _
  have hy : 0 ≤ negativeNorm f := Real.sqrt_nonneg _
  apply (sq_le_sq₀ hn (by positivity)).mp
  rw [mul_pow (2 * Real.sqrt Real.pi), mul_pow (2:ℝ) (Real.sqrt Real.pi),
    Real.sq_sqrt Real.pi_pos.le]
  have ht := mul_le_mul_of_nonneg_left (unit_energy hf hi) Real.pi_pos.le
  nlinarith only [hs, ht, mul_nonneg Real.pi_pos.le (sq_nonneg (negativeNorm f))]

/-- Bound the Fourier L¹ mass over the passband by the unsummed dyadic
shell norms. Supports arbitrary positive t, also below 1. -/
theorem mass_split {f : ℂ → ℂ} (hf : Continuous f)
    (hi : Integrable (negativeDensity f)) (t : ℝ) :
    ∃ n : ℕ, (∀ j < n, (2:ℝ)^j ≤ 2*t^2) ∧
      (∫ x in ball (0:ℂ) (2*t^2), ‖f x‖) ≤ 2 * Real.sqrt Real.pi *
        (negativeNorm f + ∑ j ∈ range n, (2:ℝ)^j * shellNorm f j) := by
  obtain ⟨n, hn, hwindow⟩ := dyadic_cover (2*t^2)
  refine ⟨n, hwindow, ?_⟩
  have hint (R : ℝ) : IntegrableOn (fun x => ‖f x‖) (ball (0:ℂ) R) :=
    (mass_integrable hf R).mono_set Metric.ball_subset_closedBall
  have hmono : (∫ x in ball (0:ℂ) (2*t^2), ‖f x‖) ≤
      ∫ x in ball (0:ℂ) ((2:ℝ)^n), ‖f x‖ :=
    setIntegral_mono_set (hint _) (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun _ hx => Metric.ball_subset_ball hn hx)
  refine hmono.trans ?_
  rw [disk_split _ hint, mul_add, Finset.mul_sum]
  exact add_le_add (unit_mass hf hi) (Finset.sum_le_sum fun j _ => shell_mass hf j)

/-- These are the only pointwise inversion estimates needed below.
The error (1/t)^b still requires a Taylor or Fourier-tail argument. -/
def InversionInput (f : ℂ → ℂ) (b : ℕ) (c Q C Z : ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → t ≤ Real.sqrt (c*Q/2) →
    Z ≤ C * ((∫ x in ball (0:ℂ) (2*t^2), ‖f x‖) + (1/t)^b)

theorem spectral_split {f : ℂ → ℂ} (hf : Continuous f) {b : ℕ} {s P c Q H C L Z : ℝ}
    (hs : 0 ≤ s) (hp : 0 ≤ P) (hc : 0 < c) (hq : 0 < Q)
    (hH : 2 ≤ H) (ht : P * c ^ (-s) ≤ H) (hC : 0 ≤ C)
    (hcost : C * (2 * Real.sqrt Real.pi + 1) ≤ H)
    (hi : Integrable (negativeDensity f)) (hd : Integrable (density f))
    (hj : Integrable (priorDensity s f)) (hprior : (∫ x, priorDensity s f x) ≤ P ^ 2)
    (plancherel : L ^ 2 = ∫ x, density f x) (inv : InversionInput f b c Q C Z) :
    FourierSplit b s c H Q (negativeNorm f) L Z (shellNorm f) := by
  refine ⟨Real.sqrt_nonneg _, fun _ => Real.sqrt_nonneg _,
    spectral_l2 hf hs hp hc hq hH ht hi hd hj hprior plancherel, ?_⟩
  intro t ht1 htQ
  obtain ⟨n, hn, hmass⟩ := mass_split hf hi t
  refine ⟨n, hn, ?_⟩
  let W := negativeNorm f + ∑ j ∈ range n, (2:ℝ)^j * shellNorm f j
  have hw : 0 ≤ W :=
    add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have ht0 := zero_lt_one.trans_le ht1
  have he : 0 ≤ (1/t)^b := by positivity
  have hmain : (∫ x in ball (0:ℂ) (2*t^2), ‖f x‖) + (1/t)^b ≤
      (2 * Real.sqrt Real.pi + 1) * (W + (1/t)^b) := by
    change _ ≤ 2 * Real.sqrt Real.pi * W at hmass
    nlinarith only [hmass, hw, mul_nonneg (Real.sqrt_nonneg Real.pi) he]
  refine (inv t ht1 htQ).trans ((mul_le_mul_of_nonneg_left hmain hC).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcost (add_nonneg hw he)

#print axioms mass_integrable
#print axioms disk_cauchy
#print axioms shell_mass
#print axioms unit_mass
#print axioms mass_split
#print axioms spectral_split

section Angular

open FourierTransform

/-- Standard real plane coordinates x₀ + i x₁. Mathlib's isometry acts
between the Euclidean norm (not the sup norm on the underlying pair)
and the usual complex norm. -/
def chart : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def turn : ℝ := 2 * Real.pi

def contrast (a z : Helmholtz.Data.Medium) : Signal :=
  Complex.ofRealCLM.compLp (a.l2 - z.l2)

/-- The real and complex realizations of the physical L² error agree. -/
theorem contrast_norm (a z : Helmholtz.Data.Medium) :
    Helmholtz.Data.energyError a z ^ 2 = ‖contrast a z‖ ^ 2 := by
  have h : ‖a.l2 - z.l2‖ ^ 2 = ∫ x : Plane, ‖(a.l2 - z.l2) x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using
      (L2.inner_def (𝕜 := ℝ) (a.l2 - z.l2) (a.l2 - z.l2))
  rw [Helmholtz.Data.energyError, h, signal_energy]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (a.l2 - z.l2)] with x hx
  change ‖(a.l2 - z.l2) x‖ ^ 2 = ‖Complex.ofRealCLM.compLp (a.l2 - z.l2) x‖ ^ 2
  rw [hx]
  exact congrArg (fun r : ℝ => r ^ 2) (Complex.ofRealLI.norm_map _).symm

/-- An a.e. identification of a continuous angular-frequency profile
with an L² Fourier representative in cyclic coordinates. -/
def AngularRepresentative (u : Signal) (f : ℂ → ℂ) : Prop :=
  ∀ᵐ η : Plane ∂volume, f (chart η) = turn⁻¹ • (𝓕 u) (turn⁻¹ • η)

/-- The 2π factors cancel: the angular normalization contributes
(2π)^{-2} and the change of variables in dimension two contributes
(2π)^2. No L²-norm identity or integrability of the profile is assumed. -/
theorem angular_energy {u : Signal} {f : ℂ → ℂ} (rep : AngularRepresentative u f) :
    Integrable (density f) ∧ ‖u‖ ^ 2 = ∫ ξ, density f ξ := by
  let G := fun η : Plane => ‖(𝓕 u) η‖ ^ 2
  have hG : Integrable G := (Lp.memLp (𝓕 u)).norm.integrable_sq
  have ht : 0 < turn := by unfold turn; positivity
  have he : (density f ∘ chart) =ᵐ[(volume : Measure Plane)]
      fun η => (turn⁻¹) ^ 2 * G (turn⁻¹ • η) := by
    filter_upwards [rep] with η hη
    change ‖f (chart η)‖ ^ 2 = (turn⁻¹)^2 * ‖(𝓕 u) (turn⁻¹ • η)‖ ^ 2
    rw [hη, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le), mul_pow]
  have hscale : (∫ η : Plane, G (turn⁻¹ • η)) = turn ^ 2 * ∫ η, G η := by
    have hc := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane) G ht.le
    rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin, smul_eq_mul] at hc
    exact hc
  constructor
  · apply (MeasureTheory.integrable_comp chart (density f)).mp
    exact ((hG.comp_smul (inv_ne_zero ht.ne')).const_mul ((turn⁻¹)^2)).congr he.symm
  · symm
    calc
      _ = ∫ η : Plane, density f (chart η) := (MeasureTheory.integral_comp chart (density f)).symm
      _ = ∫ η : Plane, (turn⁻¹)^2 * G (turn⁻¹ • η) := integral_congr_ae he
      _ = ∫ η : Plane, G η := by
        rw [integral_const_mul, hscale, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.ne',
          one_pow, one_mul]
      _ = ‖𝓕 u‖ ^ 2 := (signal_energy (𝓕 u)).symm
      _ = ‖u‖ ^ 2 := by rw [Lp.norm_fourier_eq]

theorem physical_plancherel {a z : Helmholtz.Data.Medium} {f : ℂ → ℂ}
    (rep : AngularRepresentative (contrast a z) f) :
    Integrable (density f) ∧ Helmholtz.Data.energyError a z ^ 2 = ∫ ξ, density f ξ := by
  obtain ⟨hi, he⟩ := angular_energy rep
  exact ⟨hi, (contrast_norm a z).trans he⟩

theorem negative_integrable {f : ℂ → ℂ} (hf : Continuous f) (hi : Integrable (density f)) :
    Integrable (negativeDensity f) := by
  have hw : Continuous weight := by unfold weight; fun_prop
  have hm : Measurable (negativeDensity f) :=
    hw.measurable.inv.mul (hf.norm.measurable.pow_const (2:ℕ))
  refine hi.mono_nonneg hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (negative_nonneg f)) (Filter.Eventually.of_forall ?_)
  intro x
  exact mul_le_of_le_one_left (sq_nonneg ‖f x‖)
    (inv_le_one_of_one_le₀ (weight_bounds x).1)

#print axioms contrast_norm
#print axioms angular_energy
#print axioms physical_plancherel
#print axioms negative_integrable


open scoped ContDiff

/-- The classical and Hilbert-space Fourier transforms agree on L¹ ∩ L².
The identification is tested first on complex Schwartz functions, then on
smooth, compactly supported real test functions. -/
theorem fourier_ae (u : Signal) (hu : Integrable (u : Plane → ℂ)) :
    ((𝓕 u : Signal) : Plane → ℂ) =ᵐ[(volume : Measure Plane)] (𝓕 (u : Plane → ℂ) : Plane → ℂ) := by
  have hc : Continuous (𝓕 (u : Plane → ℂ)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ Plane)
      Real.continuous_fourierChar continuous_inner hu
  have ht : 𝓕 (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution (𝓕 u) :=
    Lp.fourier_toTemperedDistribution_eq u
  have tested (p : SchwartzMap Plane ℂ) :
      (∫ x, p x • (𝓕 u) x) = ∫ x, p x • (𝓕 (u : Plane → ℂ)) x := by
    calc
      _ = Lp.toTemperedDistribution (𝓕 u) p := (Lp.toTemperedDistribution_apply _ _).symm
      _ = Lp.toTemperedDistribution u (𝓕 p) := by
        rw [← ht, TemperedDistribution.fourier_apply]
      _ = ∫ x, (𝓕 p) x • u x := Lp.toTemperedDistribution_apply _ _
      _ = _ := by
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ Plane) Real.continuous_fourierChar continuous_inner p.integrable hu
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num)
  · exact hc.locallyIntegrable
  · intro g hg hs
    have h1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
    have h2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    simpa using tested (h1.toSchwartzMap h2)

/-- The continuous, compactly supported representative of the medium difference. -/
def mediumDifference (a z : Helmholtz.Data.Medium) (x : Plane) : ℂ :=
  Complex.ofRealCLM (a.n x - z.n x)

theorem difference_ae (a z : Helmholtz.Data.Medium) :
    mediumDifference a z =ᵐ[(volume : Measure Plane)] (contrast a z : Plane → ℂ) := by
  filter_upwards [a.l2_ae, z.l2_ae, Lp.coeFn_sub a.l2 z.l2,
    Complex.ofRealCLM.coeFn_compLp (a.l2 - z.l2)] with x ha hz hsub hcoe
  change (a.l2 - z.l2) x = a.l2 x - z.l2 x at hsub
  change Complex.ofRealCLM (a.n x - z.n x) = Complex.ofRealCLM.compLp (a.l2 - z.l2) x
  rw [hcoe]
  change _ = Complex.ofRealCLM ((a.l2 - z.l2) x)
  rw [hsub, ha, hz]
  exact congrArg Complex.ofRealCLM (by ring)

theorem difference_integrable (a z : Helmholtz.Data.Medium) :
    Integrable (mediumDifference a z) := by
  have hc : Continuous (mediumDifference a z) :=
    Complex.ofRealCLM.continuous.comp (a.cont.sub z.cont)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 1)
  intro x hx
  have hle : 1 ≤ ‖x‖ := by
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  simp [mediumDifference, a.exterior x hle, z.exterior x hle]

/-- Actual Fourier integral in angular frequency coordinates. -/
def mediumProfile (a z : Helmholtz.Data.Medium) (ξ : ℂ) : ℂ :=
  turn⁻¹ • 𝓕 (mediumDifference a z) (turn⁻¹ • chart.symm ξ)

theorem profile_continuous (a z : Helmholtz.Data.Medium) :
    Continuous (mediumProfile a z) := by
  have hc : Continuous (𝓕 (mediumDifference a z)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ Plane)
      Real.continuous_fourierChar continuous_inner (difference_integrable a z)
  have ht : Continuous (fun _ : ℂ => turn⁻¹) := continuous_const
  exact ht.smul (hc.comp (ht.smul chart.symm.continuous))

theorem profile_integral (a z : Helmholtz.Data.Medium) (ξ : ℂ) :
    mediumProfile a z ξ = turn⁻¹ • ∫ x : Plane,
      Complex.exp (↑(-inner ℝ x (chart.symm ξ)) * Complex.I) • mediumDifference a z x := by
  rw [mediumProfile, Real.fourier_eq']
  apply congrArg (turn⁻¹ • ·)
  apply integral_congr_ae
  filter_upwards with x
  have he : -2 * Real.pi * inner ℝ x (turn⁻¹ • chart.symm ξ) =
      -inner ℝ x (chart.symm ξ) := by
    rw [real_inner_smul_right]
    unfold turn
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [he]

/-- The change of variables respects almost-everywhere equality. -/
theorem profile_rep (a z : Helmholtz.Data.Medium) :
    AngularRepresentative (contrast a z) (mediumProfile a z) := by
  have ht : 0 < turn := by unfold turn; positivity
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Plane) (inv_ne_zero ht.ne')
  have hi := (difference_integrable a z).congr (difference_ae a z)
  unfold AngularRepresentative
  filter_upwards [hq.ae_eq (fourier_ae (contrast a z) hi)] with η hη
  change (𝓕 (contrast a z)) (turn⁻¹ • η) =
    𝓕 (contrast a z : Plane → ℂ) (turn⁻¹ • η) at hη
  rw [mediumProfile, chart.symm_apply_apply, hη, Real.fourier_congr_ae (difference_ae a z)]

theorem medium_plancherel (a z : Helmholtz.Data.Medium) :
    Integrable (density (mediumProfile a z)) ∧
    Helmholtz.Data.energyError a z ^ 2 = ∫ ξ, density (mediumProfile a z) ξ :=
  physical_plancherel (profile_rep a z)

#print axioms fourier_ae
#print axioms difference_ae
#print axioms difference_integrable
#print axioms profile_continuous
#print axioms profile_integral
#print axioms profile_rep
#print axioms medium_plancherel

end Angular

/-- Theorem 1.1 with actual Fourier integrals. The large-Q branch assumes
the output of Corollary 3.1. The direct branch assumes the real-band
inputs (including Proposition 4.1 and the small-ball bound), before any
weighted integral is estimated or any feedback term is absorbed. -/
theorem spectral_stability {f : ℂ → ℂ} (hf : Continuous f) {b : ℕ}
    {a z : Helmholtz.Data.Medium} {s P c H K β Q D C : ℝ}
    (hs : (b:ℝ)/2 ≤ s) (hs' : s ≤ 5/2) (hp : 0 ≤ P)
    (hc : 0 < c) (hc' : c ≤ 1) (hK : 0 < K) (hβ : 1 < β)
    (hQ : K ≤ Q) (hD : 0 < D) (hH : 2 ≤ H) (ht : P * c ^ (-s) ≤ H)
    (hC : 0 ≤ C) (hcost : C * (2 * Real.sqrt Real.pi + 1) ≤ H)
    (priorL : Helmholtz.Data.energyError a z ≤ H)
    (priorZ : Helmholtz.Data.uniformError a z ≤ H)
    (hj : Integrable (priorDensity s f)) (hprior : (∫ x, priorDensity s f x) ≤ P ^ 2)
    (rep : AngularRepresentative (contrast a z) f)
    (inv : InversionInput f b c Q C (Helmholtz.Data.uniformError a z))
    (large : 1 ≤ Q → β*K ≤ Q → ∃ A d : ℝ, 0 ≤ A ∧ 0 < d ∧
      halfBall f (2*c*Q) ≤ A * Real.exp (-(d*Q)) ∧
      A * (3/d)^3 + P * (2*c) ^ (-(s + 1/2)) ≤ H)
    (direct : 1 ≤ Q → Q < β*K →
      ∃ J d N n : ℕ, (∀ j : ℕ, (2:ℝ)^j ≤ c*Q → j + 5*d ≤ N) ∧
      Nonempty (SpectralDirect f s c H K β D J d N n)) :
    Helmholtz.Data.energyError a z ≤ rateCost c H b * (D + Q ^ (-s)) ∧
    Helmholtz.Data.uniformError a z ≤
      rateCost c H b * (D ^ ((b:ℝ) / ((b:ℝ)+1)) + Q ^ (-((b:ℝ)/2))) := by
  obtain ⟨hd, plancherel⟩ := physical_plancherel rep
  have hi := negative_integrable hf hd
  have hq := hK.trans_le hQ
  have hs0 : 0 ≤ s := (by positivity : (0:ℝ) ≤ (b:ℝ)/2).trans hs
  have hlarge : 1 ≤ H := by linarith only [hH]
  refine stability ⟨hc, hc', hlarge, hq, hD, priorL, priorZ, ?_⟩ hs
  intro hq'
  have split := spectral_split hf hs0 hp hc hq hH ht hC hcost hi hd hj hprior plancherel inv
  refine ⟨negativeNorm f, shellNorm f, ?_, split⟩
  by_cases hcap : β*K ≤ Q
  · obtain ⟨A, d, ha, hd', hsmall, hbudget⟩ := large hq' hcap
    obtain ⟨input⟩ := large_from_half hf hc hq hs0 hp ha hd' hi hj hprior hsmall hbudget
    exact large_annular input hD.le hq' (zero_le_one.trans hlarge) (by linarith only [hs'])
  · have hlt := lt_of_not_ge hcap
    obtain ⟨J, d, N, n, radius, ⟨data⟩⟩ := direct hq' hlt
    exact direct_of_spectral hf hi hj hs0 hD.le hK hq (zero_lt_one.trans hβ) hlt radius data

#print axioms spectral_stability


/-- Theorem 1.1 for the canonical Fourier integral of a.n - z.n. The
Fourier representative, normalization, continuity and physical L²
identity are now consequences of the Medium assumptions alone. -/
theorem medium_stability {b : ℕ} {a z : Helmholtz.Data.Medium}
    {s P c H K β Q D C : ℝ}
    (hs : (b:ℝ)/2 ≤ s) (hs' : s ≤ 5/2) (hp : 0 ≤ P)
    (hc : 0 < c) (hc' : c ≤ 1) (hK : 0 < K) (hβ : 1 < β)
    (hQ : K ≤ Q) (hD : 0 < D) (hH : 2 ≤ H) (ht : P * c ^ (-s) ≤ H)
    (hC : 0 ≤ C) (hcost : C * (2 * Real.sqrt Real.pi + 1) ≤ H)
    (priorL : Helmholtz.Data.energyError a z ≤ H)
    (priorZ : Helmholtz.Data.uniformError a z ≤ H)
    (hj : Integrable (priorDensity s (mediumProfile a z)))
    (hprior : (∫ x, priorDensity s (mediumProfile a z) x) ≤ P ^ 2)
    (inv : InversionInput (mediumProfile a z) b c Q C (Helmholtz.Data.uniformError a z))
    (large : 1 ≤ Q → β*K ≤ Q → ∃ A d : ℝ, 0 ≤ A ∧ 0 < d ∧
      halfBall (mediumProfile a z) (2*c*Q) ≤ A * Real.exp (-(d*Q)) ∧
      A * (3/d)^3 + P * (2*c) ^ (-(s + 1/2)) ≤ H)
    (direct : 1 ≤ Q → Q < β*K → ∃ J d N n : ℕ,
      (∀ j : ℕ, (2:ℝ)^j ≤ c*Q → j + 5*d ≤ N) ∧
      Nonempty (SpectralDirect (mediumProfile a z) s c H K β D J d N n)) :
    Helmholtz.Data.energyError a z ≤ rateCost c H b * (D + Q ^ (-s)) ∧
    Helmholtz.Data.uniformError a z ≤
      rateCost c H b * (D ^ ((b:ℝ) / ((b:ℝ)+1)) + Q ^ (-((b:ℝ)/2))) :=
  spectral_stability (profile_continuous a z) hs hs' hp hc hc' hK hβ hQ hD hH ht hC hcost
    priorL priorZ hj hprior (profile_rep a z) inv large direct

#print axioms medium_stability

end Helmholtz.Nontrapping
end
