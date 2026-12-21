import Helmholtz.SimpleRigidity
import Helmholtz.SimplePhase

/-!
# From a WKB field difference to clipping on the period square

The complex field V is the scaled observed trace difference. R consists
of the lower-order amplitudes and the two remainders, extended by zero
away from the region where the expansion is used. It need only be square
integrable. The WKB representation and its norm estimates remain inputs.
-/

noncomputable section
open MeasureTheory
namespace Helmholtz.Simple

theorem region_integration {T : Type*} [MeasurableSpace T] (μ : Measure T)
    {S : Set T} (hS : MeasurableSet S) :
    Phase.Integration (fun t => t ∈ S) (fun f : T → ℝ => IntegrableOn f S μ)
      (fun f => ∫ t in S, f t ∂μ) where
  add_mem := fun {_ _} hf hg => Integrable.add hf hg
  scale_mem := fun {_} hf c => Integrable.const_mul hf c
  mono := fun {_ _} hf hg h => integral_mono_ae hf hg (ae_restrict_of_forall_mem hS h)
  add := fun {_ _} hf hg => integral_add hf hg
  scale := fun {_} _ c => integral_const_mul c _

theorem real_pair_energy (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

theorem wave_add (θ t : ℝ) : wave (θ + t) = wave θ * wave t := by
  unfold wave
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The phase of the second leading term is removed by a common rotation.
A zero travel-time difference needs no amplitude information. -/
theorem dephase {c t : ℝ} {V E : ℂ}
    (h : t = 0 ∨ ∃ a b θ : ℝ, c ≤ a ∧ c ≤ b ∧
      V - E = (a : ℂ) * wave (θ + t) - (b : ℂ) * wave θ) :
    Phase.Rotated c (phaseGap t ^ 2) (‖V‖ ^ 2) (‖E‖ ^ 2) := by
  rcases h with ht | ⟨a, b, θ, ha, hb, hv⟩
  · exact Or.inl ⟨by simp [ht, phaseGap, wave], sq_nonneg _, sq_nonneg _⟩
  let q := wave θ
  have hq : ‖q‖ = 1 := wave_unit θ
  have hn : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  have he : V / q - E / q = (a : ℂ) * wave t - (b : ℂ) := by
    rw [← sub_div, div_eq_iff hn, hv, wave_add]
    unfold q
    ring
  refine Or.inr ⟨a, b, (wave t).re, (wave t).im, (V/q).re, (V/q).im,
    (E/q).re, (E/q).im, ha, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [real_pair_energy, wave_unit, one_pow]
  · unfold phaseGap
    rw [← real_pair_energy, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero]
  · simpa [Complex.mul_re] using congrArg Complex.re he
  · simpa [Complex.mul_im] using congrArg Complex.im he
  · rw [real_pair_energy, norm_div, hq, div_one]
  · rw [real_pair_energy, norm_div, hq, div_one]

def periodRegion (L : ℝ) : Set (ℝ × ℝ) := Set.Ioc 0 L ×ˢ Set.Ioc 0 L

theorem period_integrable (L : ℝ) {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    IntegrableOn (Function.uncurry f) (periodRegion L) := by
  have hi : IntegrableOn (Function.uncurry f)
      (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hi.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

theorem box_integral {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    box L f = ∫ p in periodRegion L, f p.1 p.2 := by
  have h := period_integrable L hf
  unfold box
  simp only [intervalIntegral.integral_of_le hL]
  exact (setIntegral_prod (μ := volume) (ν := volume) (s := Set.Ioc 0 L)
    (t := Set.Ioc 0 L) (Function.uncurry f) h).symm

/-- The far-field mismatch η and the residual scale k⁻¹ stay distinct.
The transfer estimate allows the k⁻¹ prior error alongside η. -/
theorem trace_to_phase {L k c C η : ℝ} {w : ℝ → ℝ → ℝ} {V E : ℝ × ℝ → ℂ}
    (hL : 0 ≤ L) (hk : 0 < k) (hc : 0 < c) (hη : 0 ≤ η)
    (hw : Continuous (Function.uncurry w))
    (hsep : ∀ p ∈ periodRegion L, w p.1 p.2 = 0 ∨
      ∃ a b θ : ℝ, c ≤ a ∧ c ≤ b ∧
        V p - E p = (a : ℂ) * wave (θ + k * w p.1 p.2) - (b : ℂ) * wave θ)
    (hv : IntegrableOn (fun p => ‖V p‖ ^ 2) (periodRegion L))
    (he : IntegrableOn (fun p => ‖E p‖ ^ 2) (periodRegion L))
    (hV : (∫ p in periodRegion L, ‖V p‖ ^ 2) ≤ (C * (η + k⁻¹)) ^ 2)
    (hE : (∫ p in periodRegion L, ‖E p‖ ^ 2) ≤ (C * k⁻¹) ^ 2) :
    box L (phaseEnergy k w) ≤ (2 * C * (η + k⁻¹) / c) ^ 2 := by
  have hS : MeasurableSet (periodRegion L) := measurableSet_Ioc.prod measurableSet_Ioc
  have h₁ := region_integration volume hS
  have hg := period_integrable L (energy_continuous k hw)
  have hh := Phase.phase_energy h₁ hc.le hη (inv_nonneg.mpr hk.le) hg hv he
    (fun p hp => dephase (t := k * w p.1 p.2) ((hsep p hp).imp_left (fun h => by rw [h, mul_zero]))) hV hE
  rw [box_integral hL (energy_continuous k hw), div_pow, le_div_iff₀ (by positivity), mul_comm]
  exact hh

/-- The first estimate and the decomposition in Lemma 5.4, without
assuming any bound on the nonlinear phase mismatch itself. -/
theorem clipping_from_traces {L k m c C H η Y : ℝ} {w d : ℝ → ℝ → ℝ} {V E : ℝ × ℝ → ℂ}
    (hL : 0 ≤ L) (hk : 0 < k) (hm : 1 < m) (hc : 0 < c) (hC : 0 ≤ C)
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hY : 0 ≤ Y)
    (hw : Continuous (Function.uncurry w)) (hd : Continuous (Function.uncurry d))
    (hder : ∀ s t, HasDerivAt (w s) (d s t) t)
    (hz : ∀ s, w s s = 0) (hsym : ∀ s t, w s t = w t s)
    (hgrad : ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L,
      |d s t| ≤ H * Y ^ ((m - 1) / (m + 1)))
    (henergy : periodSq L w = Y ^ 2)
    (hsep : ∀ p ∈ periodRegion L, w p.1 p.2 = 0 ∨
      ∃ a b θ : ℝ, c ≤ a ∧ c ≤ b ∧
        V p - E p = (a : ℂ) * wave (θ + k * w p.1 p.2) - (b : ℂ) * wave θ)
    (hv : IntegrableOn (fun p => ‖V p‖ ^ 2) (periodRegion L))
    (he : IntegrableOn (fun p => ‖E p‖ ^ 2) (periodRegion L))
    (hV : (∫ p in periodRegion L, ‖V p‖ ^ 2) ≤ (C * (η + k⁻¹)) ^ 2)
    (hE : (∫ p in periodRegion L, ‖E p‖ ^ 2) ≤ (C * k⁻¹) ^ 2) :
    let D := 2 * C * (η + k⁻¹) / c
    let A := H ^ ((m + 1) / 2)
    let J := H * A ^ ((m - 1) / (m + 1))
    Y ≤ 2 * (D / k) + A * D ^ (m + 1) ∧ Clipped w L k m D J := by
  have hphase := trace_to_phase hL hk hc hη hw hsep hv he hV hE
  exact phaseband hL hk hm hH (by positivity : 0 ≤ 2 * C * (η + k⁻¹) / c)
    hY hw hd hder hz hsym hgrad hphase henergy

#print axioms region_integration
#print axioms real_pair_energy
#print axioms wave_add
#print axioms dephase
#print axioms period_integrable
#print axioms box_integral
#print axioms trace_to_phase
#print axioms clipping_from_traces
end Helmholtz.Simple
end
