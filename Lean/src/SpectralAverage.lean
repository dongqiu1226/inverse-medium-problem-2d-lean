import CandidateCone

/- Appendix B.1, lines 2934–2942. Alternative argument for the two tails.
A constant sequence of translated moments of an L¹ Fourier density must
vanish. We only use the real part of the moments. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace Helmholtz.Concentration.Lines

def stepPhase (d t : ℝ) := wave (-(d*t))
def avgPhase (d t : ℝ) := (1 + stepPhase d t) / 2

theorem step_norm (d t : ℝ) : ‖stepPhase d t‖ = 1 := by
  simp [stepPhase,wave,Complex.norm_exp]

theorem average_le (d t : ℝ) : ‖avgPhase d t‖ ≤ 1 := by
  have he : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [avgPhase,norm_div,he,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  have h := norm_add_le (1:ℂ) (stepPhase d t)
  rw [norm_one,step_norm] at h
  linarith

theorem average_strict {d t : ℝ} (hne : stepPhase d t ≠ 1) :
    ‖avgPhase d t‖ < 1 := by
  have hsum (z : ℂ) : ‖1+z‖^2 + ‖z-1‖^2 = 2 + 2*‖z‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  have h := hsum (stepPhase d t)
  rw [step_norm] at h
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have he : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [avgPhase,norm_div,he,div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
  nlinarith [sq_pos_of_pos hp]

theorem average_ae {d : ℝ} (hd : d ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, ‖avgPhase d t‖ < 1 := by
  let f (k : ℤ) := (k:ℝ)*(2*Real.pi)/d
  have hn : ∀ᵐ t : ℝ ∂volume, t ∉ Set.range f := by
    rw [ae_iff]
    simp only [not_not]
    exact (Set.countable_range f).measure_zero (volume : Measure ℝ)
  filter_upwards [hn] with t ht
  apply average_strict
  intro he
  rw [stepPhase,wave,Complex.exp_eq_one_iff] at he
  obtain ⟨k,hk⟩ := he
  apply ht
  refine ⟨k,?_⟩
  unfold f
  rw [div_eq_iff hd]
  have hi := congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at hi
  linarith

def spectralAverage (A : ℝ → ℂ) (d : ℝ) (n k : ℕ) (t : ℝ) :=
  avgPhase d t ^ n * stepPhase d t ^ k * A t

theorem integrable_average {A : ℝ → ℂ} (ha : Integrable A volume) (d : ℝ) (n k : ℕ) :
    Integrable (spectralAverage A d n k) volume := by
  have hc : Continuous (fun t => avgPhase d t ^ n * stepPhase d t ^ k) := by
    unfold avgPhase stepPhase wave
    fun_prop
  refine ha.norm.mono' (hc.aestronglyMeasurable.mul ha.aestronglyMeasurable) ?_
  filter_upwards with t
  simp only [spectralAverage,norm_mul,norm_pow,step_norm,one_pow,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (average_le _ _))

theorem spectral_zero {A : ℝ → ℂ} (ha : Integrable A volume) {d : ℝ} (hd : d ≠ 0)
    {C : ℝ} (h : ∀ k : ℕ, (∫ t : ℝ, stepPhase d t ^ k * A t).re = C) :
    C = 0 := by
  have he (n k : ℕ) : (∫ t : ℝ, spectralAverage A d n k t).re = C := by
    induction n generalizing k with
    | zero => simpa only [spectralAverage,pow_zero,one_mul] using h k
    | succ n ih =>
      have hid : spectralAverage A d (n+1) k = fun t =>
          (2:ℂ)⁻¹ * (spectralAverage A d n k t + spectralAverage A d n (k+1) t) := by
        funext t
        unfold spectralAverage avgPhase
        rw [pow_succ _ n,pow_succ _ k]
        ring
      rw [hid,integral_const_mul,integral_add (integrable_average ha d n k)
        (integrable_average ha d n (k+1))]
      rw [show (2:ℂ)⁻¹ = ((2⁻¹:ℝ):ℂ) by simp]
      simp only [Complex.mul_re,ofReal_re,ofReal_im,Complex.add_re,zero_mul,sub_zero,
        ih k,ih (k+1)]
      ring
  have ht : Tendsto (fun n : ℕ => ∫ t : ℝ, spectralAverage A d n 0 t)
      atTop (𝓝 (0:ℂ)) := by
    have lim : ∀ᵐ t : ℝ ∂volume, Tendsto (fun n => spectralAverage A d n 0 t)
        atTop (𝓝 (0:ℂ)) := by
      filter_upwards [average_ae hd] with t ht
      simpa only [spectralAverage,pow_zero,mul_one,zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht).mul
          (tendsto_const_nhds (x := A t))
    have hbound (n : ℕ) : ∀ᵐ t : ℝ ∂volume, ‖spectralAverage A d n 0 t‖ ≤ ‖A t‖ := by
      filter_upwards with t
      simp only [spectralAverage,pow_zero,mul_one,norm_mul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (average_le _ _))
    have hzero : (∫ _t : ℝ, (0:ℂ)) = 0 := by simp
    rw [← hzero]
    exact tendsto_integral_of_dominated_convergence (fun t => ‖A t‖)
      (fun n => (integrable_average ha d n 0).aestronglyMeasurable) ha.norm hbound lim
  have hr : Tendsto (fun _n : ℕ => C) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,he,Complex.zero_re] using
      (Complex.continuous_re.tendsto _).comp ht
  exact tendsto_nhds_unique tendsto_const_nhds hr

#print axioms step_norm
#print axioms average_le
#print axioms average_strict
#print axioms average_ae
#print axioms integrable_average
#print axioms spectral_zero
end Helmholtz.Concentration.Lines
end
