import HourFTerminalCosine
import HourFSpectralPositive

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.P1S4Actual (Pure fixedOp lift)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Local (cutoff truncate cutoff_one cutoff_zero cutoff_mult)
open Helmholtz.Interfaces (Pair Smoothing LimitUniqueness Trajectory)
open Helmholtz.ShortSymbol (Symbol)


open Helmholtz.P1S4Calculus (energy)
open Helmholtz.Instability.P1Strip (Test)

def characterAt (x s : ℝ) : ℂ := Complex.exp (((2*π*s*x:ℝ):ℂ)*Complex.I)
def evenWave (x s : ℝ) : ℂ := (characterAt x s + characterAt (-x) s) * (2:ℂ)⁻¹

theorem character_norm (x s : ℝ) : ‖characterAt x s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem even_norm (x s : ℝ) : ‖evenWave x s‖ ≤ 1 := by
  rw [evenWave,norm_mul,norm_inv]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [character_norm,character_norm]
  norm_num

variable {g : ℝ → ℂ}

theorem invert_character (hg : Test g) (x : ℝ) :
    (∫ s : ℝ, 𝓕 g s * characterAt x s) = g x := by
  have he := hg.int.fourierInv_fourier_eq hg.transform_integrable
    (hg.smooth.continuous.continuousAt (x:=x))
  rw [Real.fourierInv_eq'] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with s
  rw [characterAt,Real.inner_apply,smul_eq_mul,mul_comm]
  rw [show 2*π*(s*x) = 2*π*s*x by ring]

theorem character_integrable (hg : Test g) (x : ℝ) :
    Integrable (fun s => 𝓕 g s * characterAt x s) := by
  have hc : Continuous (characterAt x) := by unfold characterAt; fun_prop
  refine hg.transform_integrable.norm.mono'
    (hg.transform_integrable.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards with s
  rw [norm_mul,character_norm,mul_one]

theorem invert_even (hg : Test g) (he : ∀ x, g (-x) = g x) (x : ℝ) :
    (∫ s : ℝ, 𝓕 g s * evenWave x s) = g x := by
  simp only [evenWave,← mul_assoc,mul_add]
  rw [integral_mul_const,integral_add (character_integrable hg x)
    (character_integrable hg (-x)),invert_character hg,invert_character hg,he]
  ring

theorem wave_continuous (hg : Test g) (h₀ : g 0 = 0) :
    Continuous (fun z : ℂ => g (Real.sqrt (energy z))) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.re = 0
  · refine (continuousAt_const (y:=(0:ℂ))).congr ?_
    obtain ⟨R,hR,hb⟩ := hg.compact.isCompact.isBounded.exists_pos_norm_le
    have ht := (Complex.continuous_re.continuousAt (x:=z)).eventually
      (Iio_mem_nhds (show z.re < (R^2+2)⁻¹ by rw [hz]; positivity))
    filter_upwards [ht] with w hw
    change 0 = g (Real.sqrt (energy w))
    symm
    by_contra hn
    have hp : 0 < energy w := lt_of_not_ge fun h =>
      hn ((congrArg g (Real.sqrt_eq_zero_of_nonpos h)).trans h₀)
    have hq := hb _ (subset_tsupport g hn)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hq
    have h₁ := (Real.sqrt_le_iff).mp hq
    have h₂ : 0 < w.re := inv_pos.mp (by unfold energy at hp; linarith)
    have h₃ := (inv_lt_inv₀ (show 0 < (R^2+2)⁻¹ by positivity) h₂).mpr hw
    rw [inv_inv] at h₃
    unfold energy at h₁
    linarith [h₁.2]
  have hc : ContinuousAt energy z := (Complex.continuous_re.continuousAt.inv₀ hz).sub
    continuousAt_const
  exact hg.smooth.continuous.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp hc)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Φ : Coordinates μ}
    {p : Ω → ℝ} {J : Op} {C : ℝ → Op}

def cosineFactor (p : Ω → ℝ) (s : ℝ) (ξ : Ω) : ℂ :=
  evenWave (Real.sqrt (p ξ)) s

theorem cosine_multiplier (onto : Function.Surjective Φ) (hp : Measurable p) :
    ∃ C : ℝ → Op, (∀ s, ‖C s‖ ≤ 1) ∧ ∀ s, Mult Φ (cosineFactor p s) (C s) := by
  have hm (s : ℝ) : Measurable (cosineFactor p s) := by
    unfold cosineFactor evenWave characterAt
    fun_prop
  choose C hC hmult using fun s => spectral_multiplier Φ onto (hm s) zero_le_one
    (fun ξ => even_norm _ _)
  exact ⟨C,hC,hmult⟩

theorem cos_test (onto : Function.Surjective Φ) (hp : Measurable p)
    (hp₀ : ∀ ξ, 0 ≤ p ξ)
    (hJ : Mult Φ (fun ξ => Helmholtz.P1S4Spectrum.coordinate (SpectralMap.index hp₀ ξ)) J)
    (hg : Test g) (h₀ : g 0 = 0) :
    Mult Φ (fun ξ => g (Real.sqrt (p ξ))) (cfc (fun z : ℂ => g (Real.sqrt (energy z))) J) := by
  have hi := SpectralMap.measurable_index hp hp₀
  rw [mult_extensional hJ (SpectralMap.action onto hi Helmholtz.P1S4Spectrum.coordinate)]
  simpa only [SpectralMap.eval_index] using
    (SpectralMap.naturality onto hi _ (wave_continuous hg h₀))

theorem mult_matrix {a : Ω → ℂ} {A : Op} (hA : Mult Φ a A) (f k : Signal) :
    inner ℂ k (A f) = ∫ ξ, a ξ * pairDensity Φ f k ξ ∂μ := by
  rw [← Φ.inner_map_map k (A f),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hA f] with ξ hξ
  rw [RCLike.inner_apply,hξ,pairDensity,mul_assoc]

theorem cosine_inversion [SFinite μ] (onto : Function.Surjective Φ) (hp : Measurable p)
    (hp₀ : ∀ ξ, 0 ≤ p ξ)
    (hJ : Mult Φ (fun ξ => Helmholtz.P1S4Spectrum.coordinate (SpectralMap.index hp₀ ξ)) J)
    (hc : ∀ s, Mult Φ (cosineFactor p s) (C s))
    (hg : Test g) (h₀ : g 0 = 0) (he : ∀ x, g (-x) = g x) (f k : Signal) :
    inner ℂ k (cfc (fun z : ℂ => g (Real.sqrt (energy z))) J f) =
      ∫ s : ℝ, 𝓕 g s * inner ℂ k (C s f) := by
  let F := fun s ξ => 𝓕 g s * (cosineFactor p s ξ * pairDensity Φ f k ξ)
  have hbase := hg.transform_integrable.mul_prod (density_integrable Φ f k)
  have hmeas : Measurable (fun z : ℝ × Ω => cosineFactor p z.1 z.2) := by
    unfold cosineFactor evenWave characterAt
    fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ) := by
    apply (hbase.aestronglyMeasurable.mul hmeas.aestronglyMeasurable).congr
    filter_upwards with z
    unfold Function.uncurry F
    rw [Pi.mul_apply]
    ring
  have hi : Integrable (Function.uncurry F) (volume.prod μ) := by
    apply (hg.transform_integrable.norm.mul_prod (density_integrable Φ f k).norm).mono' hm
    filter_upwards with z
    simp only [Function.uncurry,F,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (even_norm _ _)) (norm_nonneg _)
  rw [mult_matrix (cos_test onto hp hp₀ hJ hg h₀)]
  have hs (s : ℝ) : 𝓕 g s * inner ℂ k (C s f) = ∫ ξ, F s ξ ∂μ := by
    rw [mult_matrix (hc s)]
    exact (integral_const_mul _ _).symm
  simp_rw [hs]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [F,← mul_assoc,integral_mul_const,cosineFactor,invert_even hg he]

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
end
