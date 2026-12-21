import WindowSpectralCut

/-!
Lemma 4.3. Physical wave number reparametrization in the convention
where the energy is (h κ)². The positive-frequency interval is
[A/h,B/h]. This is a conditional choice of parametrization, not an
identification with any other spectral convention.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {A B h T σ : ℝ}

def energyOf (h κ : ℝ) := (h*κ)^2

theorem energy_derivative (h κ : ℝ) :
    HasDerivAt (energyOf h) (2*h^2*κ) κ := by
  have hd := ((hasDerivAt_id' κ).const_mul h).pow 2
  unfold energyOf
  convert! hd using 1 <;> norm_num <;> ring

/-- Direct substitution via a primitive of a continuous vector-valued
integrand. Both endpoints and the orientation of the interval are
checked before using the fundamental theorem. -/
theorem energy_substitution {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V]
    (hh : 0 < h) (ha : 0 ≤ A) (hab : A ≤ B)
    (F : ℝ → V) (hf : Continuous F) :
    (∫ s in Ioc (A^2) (B^2), F s) =
      ∫ κ in Ioc (A/h) (B/h), (2*h^2*κ) • F (energyOf h κ) := by
  let G := fun u : ℝ => ∫ s in (A^2)..u, F s
  have dG (u : ℝ) : HasDerivAt G (F u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (A^2) u)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hd (κ : ℝ) (_ : κ ∈ uIcc (A/h) (B/h)) :
      HasDerivAt (fun t => G (energyOf h t)) ((2*h^2*κ) • F (energyOf h κ)) κ :=
    (dG (energyOf h κ)).scomp κ (energy_derivative h κ)
  have hc : Continuous (fun κ => (2*h^2*κ) • F (energyOf h κ)) := by
    have he : Continuous (energyOf h) := by unfold energyOf; fun_prop
    exact (continuous_const.mul continuous_id).smul (hf.comp he)
  have ends (s : ℝ) : energyOf h (s/h) = s^2 := by
    unfold energyOf
    field_simp [hh.ne']
  rw [← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hab hh.le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
    ends,ends]
  unfold G
  rw [intervalIntegral.integral_same,sub_zero,
    intervalIntegral.integral_of_le (pow_le_pow_left₀ ha hab 2)]

def timeAmplitude (U : ℝ → Op) (σ h k T : ℝ) (f g : Signal) :=
  ∫ t in Ioc 0 T, oscillation (σ*t/h) k * inner ℂ g (U t f)

theorem undamped_scalar (σ h k t : ℝ) :
    damp σ h k 0 t = oscillation (σ*t/h) k := by
  rw [damp_energy σ h k 0 t]
  simp [damp,pole]

theorem time_pair (U : ℝ → Op) (f g : Signal)
    (hc : Continuous (fun t => U t f)) (ht : 0 ≤ T) (σ h k : ℝ) :
    inner ℂ g (timePiece U σ h k 0 0 T f) =
      -rate σ h * timeAmplitude U σ h k T f g := by
  have hd : Continuous (damp σ h k 0) := by unfold damp; fun_prop
  have hi : IntegrableOn (drive U σ h k 0 f) (Ioc 0 T) :=
    (((continuous_const (y := -rate σ h)).smul (hd.smul hc)).intervalIntegrable (μ := volume) 0 T).1
  have he := (((innerSL ℂ g).restrictScalars ℝ).integral_comp_comm hi).symm
  rw [timePiece,intervalIntegral.integral_of_le ht]
  change inner ℂ g (∫ t in Ioc 0 T, drive U σ h k 0 f t) =
    ∫ t in Ioc 0 T, inner ℂ g (drive U σ h k 0 f t) at he
  rw [he,timeAmplitude,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [drive,wave,undamped_scalar,inner_smul_right,inner_smul_right] <;> ring


def waveDensity (U : ℝ → Op) (σ h T : ℝ) (w : ℝ → ℂ)
    (f g : Signal) (κ : ℝ) :=
  (κ:ℂ) * w (energyOf h κ) * timeAmplitude U σ h (energyOf h κ) T f g

def waveAverage (U : ℝ → Op) (σ h T A B : ℝ) (w : ℝ → ℂ) (f g : Signal) :=
  ∫ κ in Ioc (A/h) (B/h), waveDensity U σ h T w f g κ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {U : ℝ → Op}

theorem phase_coefficient (hh : 0 < h) (σ : ℝ) :
    ((2*h^2 : ℝ) : ℂ) * (-rate σ h) = 2*(h:ℂ)*(σ:ℂ)*Complex.I := by
  have hne : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold rate
  push_cast
  field_simp [hne] <;> ring

theorem wave_number_formula (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (hσ : |σ| = 1) (hh : 0 < h) (ht : 0 ≤ T)
    (ha : 0 ≤ A) (hab : A ≤ B) {w : ℝ → ℂ} (hw : Continuous w)
    {f : Signal} (hc : Continuous (fun t => U t f)) (g : Signal) :
    IntegrableOn (waveDensity U σ h T w f g) (Ioc (A/h) (B/h)) ∧
    shortAverage U σ h 0 T (A^2) (B^2) w f g =
      (2*(h:ℂ)*(σ:ℂ)*Complex.I) * waveAverage U σ h T A B w f g := by
  have hcont : Continuous (fun k => timePiece U σ h k 0 0 T f) := by
    apply continuous_iff_continuousAt.mpr
    intro k
    exact time_limit ev hσ hh ht hc tendsto_id tendsto_const_nhds
      (Filter.Eventually.of_forall fun _ => le_rfl)
  have htA : Continuous (fun k => timeAmplitude U σ h k T f g) := by
    have hr : -rate σ h ≠ 0 := by
      apply norm_pos_iff.mp
      rw [rate_norm hσ hh]
      positivity
    have he : (fun k => timeAmplitude U σ h k T f g) =
        fun k => (-rate σ h)⁻¹ * inner ℂ g (timePiece U σ h k 0 0 T f) := by
      funext k
      rw [time_pair U f g hc ht,← mul_assoc,inv_mul_cancel₀ hr,one_mul]
    rw [he]
    exact continuous_const.mul (continuous_const.inner hcont)
  have he : Continuous (energyOf h) := by unfold energyOf; fun_prop
  have hi : Continuous (waveDensity U σ h T w f g) :=
    (Complex.continuous_ofReal.mul (hw.comp he)).mul (htA.comp he)
  refine ⟨(hi.intervalIntegrable _ _).1,?_⟩
  let F := fun k => w k * inner ℂ g (timePiece U σ h k 0 0 T f)
  have hF : Continuous F := hw.mul (continuous_const.inner hcont)
  change (∫ k in Ioc (A^2) (B^2), F k) = _
  rw [energy_substitution hh ha hab F hF,waveAverage,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
  unfold F waveDensity
  dsimp only
  rw [time_pair U f g hc ht,Complex.real_smul,← phase_coefficient hh σ,Complex.ofReal_mul]
  ring

theorem physical_jump {Up Um : ℝ → Op}
    (ep : ∀ t, Mult Φ (phase E (1*t) h) (Up t))
    (em : ∀ t, Mult Φ (phase E (-1*t) h) (Um t))
    (hh : 0 < h) (ht : 0 ≤ T) (ha : 0 ≤ A) (hab : A ≤ B)
    {w : ℝ → ℂ} (hw : Continuous w)
    {f : Signal} (cp : Continuous (fun t => Up t f))
    (cm : Continuous (fun t => Um t f)) (g : Signal) :
    shortJump Up Um h 0 T (A^2) (B^2) w f g =
      ((h:ℂ)/(Real.pi:ℂ)) *
      (waveAverage Up 1 h T A B w f g + waveAverage Um (-1) h T A B w f g) := by
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [shortJump,(wave_number_formula ep (by norm_num) hh ht ha hab hw cp g).2,
    (wave_number_formula em (by norm_num) hh ht ha hab hw cm g).2,
    jumpScale,Complex.ofReal_one,Complex.ofReal_neg,Complex.ofReal_one]
  field_simp [hp,Complex.I_ne_zero] <;> ring

#print axioms energy_derivative
#print axioms energy_substitution
#print axioms undamped_scalar
#print axioms time_pair
#print axioms phase_coefficient
#print axioms wave_number_formula
#print axioms physical_jump

end Helmholtz.Nontrapping.WindowCommutators.Stone
end
