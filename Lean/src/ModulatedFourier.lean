import Helmholtz.Concentration

/-!
# Continuous Fourier estimates for fixed envelopes with a cosine carrier

Class C, Section 6, verification tools for the perturbation bounds of
lines 2181–2280 and the scale choice of lines 2597–2614.
These results concern an arbitrary envelope f and do not identify the
specific medium of the manuscript. No lattice approximation is used.

The transform is Helmholtz.Concentration.hat, with the factor 1/(2π)
and the negative exponential. All energies are Bochner integrals on
the full real Euclidean plane. The weighted integrability hypotheses
are explicit to exclude the zero-by-default value of divergent integrals.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Helmholtz.Instability.Profile
open Helmholtz.Concentration

/-- The frequency w is an arbitrary vector, not an integer multiple. -/
def phase (w z : Plane) : ℂ :=
  Complex.exp ((inner ℝ z w : ℂ) * Complex.I)

def modulate (w : Plane) (f : Plane → ℂ) (z : Plane) := phase w z * f z

def cosine (w : Plane) (f : Plane → ℂ) (z : Plane) : ℂ :=
  (Real.cos (inner ℝ z w) : ℂ) * f z

def scaleProfile (a : ℝ) (g : Plane → ℂ) (z : Plane) : ℂ := (a : ℂ) * g z

theorem phase_norm (w z : Plane) : ‖phase w z‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

theorem phase_continuous (w : Plane) : Continuous (phase w) := by
  unfold phase
  fun_prop

theorem cosine_split (w : Plane) (f : Plane → ℂ) (z : Plane) :
    cosine w f z = (modulate w f z + modulate (-w) f z) / 2 := by
  unfold cosine modulate phase
  rw [inner_neg_right, Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
  ring

theorem support_inherited (w : Plane) (f : Plane → ℂ) (a : ℝ) :
    tsupport (scaleProfile a (cosine w f)) ⊆ tsupport f := by
  apply closure_mono
  intro z hz
  change scaleProfile a (cosine w f) z ≠ 0 at hz
  change f z ≠ 0
  intro h
  exact hz (by simp [scaleProfile, cosine, h])

theorem compact_modulation {f : Plane → ℂ} (hf : HasCompactSupport f)
    (w : Plane) (a : ℝ) : HasCompactSupport (scaleProfile a (cosine w f)) := by
  exact IsCompact.of_isClosed_subset hf isClosed_closure (support_inherited w f a)

theorem regular_modulation {f : Plane → ℂ} {m : ℕ} (hf : ContDiff ℝ m f)
    (w : Plane) (a : ℝ) : ContDiff ℝ m (scaleProfile a (cosine w f)) := by
  have hi : ContDiff ℝ m (fun z : Plane => inner ℝ z w) :=
    contDiff_id.inner ℝ contDiff_const
  have hc : ContDiff ℝ m (fun z : Plane => Real.cos (inner ℝ z w)) :=
    Real.contDiff_cos.comp hi
  unfold scaleProfile cosine
  exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp hc).mul hf)

theorem modulate_integrable {f : Plane → ℂ} (hf : Integrable f) (w : Plane) :
    Integrable (modulate w f) := by
  refine hf.norm.mono' ((phase_continuous w).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) ?_
  filter_upwards with z
  change ‖phase w z * f z‖ ≤ ‖f z‖
  rw [norm_mul, phase_norm, one_mul]

theorem cosine_integrable {f : Plane → ℂ} (hf : Integrable f) (w : Plane) :
    Integrable (cosine w f) := by
  have he : cosine w f = fun z => (modulate w f z + modulate (-w) f z) * (2 : ℂ)⁻¹ := by
    funext z
    rw [cosine_split, div_eq_mul_inv]
  rw [he]
  exact ((modulate_integrable hf w).add (modulate_integrable hf (-w))).mul_const _

theorem character_identity (ξ z : Plane) :
    Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) = phase (-ξ) z := by
  unfold phase
  rw [inner_neg_right, Complex.ofReal_neg]
  exact congrArg Complex.exp (by ring)

theorem hat_continuous {f : Plane → ℂ} (hf : Integrable f) : Continuous (hat f) := by
  have he : hat f = fun ξ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ z, modulate (-ξ) f z) := by
    funext ξ
    unfold hat
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    rw [character_identity] <;> rfl
  rw [he]
  apply continuous_const.mul
  apply continuous_of_dominated (bound := fun z => ‖f z‖)
  · intro ξ
    exact (modulate_integrable hf (-ξ)).aestronglyMeasurable
  · intro ξ
    filter_upwards with z
    simp [modulate, phase_norm]
  · exact hf.norm
  · filter_upwards with z
    unfold modulate phase
    fun_prop

theorem hat_shift (f : Plane → ℂ) (w ξ : Plane) :
    hat (modulate w f) ξ = hat f (ξ-w) := by
  unfold hat
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  unfold modulate phase
  rw [← mul_assoc, ← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
  have he : -Complex.I * (inner ℝ z ξ : ℂ) + (inner ℝ z w : ℂ) * Complex.I =
      -Complex.I * ((inner ℝ z ξ : ℂ) - (inner ℝ z w : ℂ)) := by ring
  rw [he]

/-- Exact two-frequency decomposition, with interference retained. -/
theorem hat_cosine {f : Plane → ℂ} (hf : Integrable f) (w ξ : Plane) :
    hat (cosine w f) ξ = (hat f (ξ-w) + hat f (ξ+w)) / 2 := by
  have split :
      hat (cosine w f) ξ = (hat (modulate w f) ξ + hat (modulate (-w) f) ξ) / 2 := by
    have h₁ := modulate_integrable (modulate_integrable hf w) (-ξ)
    have h₂ := modulate_integrable (modulate_integrable hf (-w)) (-ξ)
    have he : (fun z => Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * cosine w f z) =
        (fun z => (modulate (-ξ) (modulate w f) z + modulate (-ξ) (modulate (-w) f) z) *
          (2:ℂ)⁻¹) := by
      funext z
      rw [character_identity, cosine_split]
      change phase (-ξ) z * ((modulate w f z + modulate (-w) f z) / 2) =
        (phase (-ξ) z * modulate w f z + phase (-ξ) z * modulate (-w) f z) * (2:ℂ)⁻¹
      ring
    unfold hat
    rw [he, integral_mul_const, integral_add h₁ h₂]
    simp only [character_identity, modulate]
    ring
  rw [split, hat_shift, hat_shift, sub_neg_eq_add]

theorem hat_scale (a : ℝ) (f : Plane → ℂ) (ξ : Plane) :
    hat (scaleProfile a f) ξ = (a : ℂ) * hat f ξ := by
  have he : (fun z => Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * scaleProfile a f z) =
      (fun z => (a : ℂ) * (Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * f z)) := by
    funext z
    unfold scaleProfile
    ring
  unfold hat
  rw [he, integral_const_mul]
  ring

/-- Squared H^(5/2) uses the fifth power of the Japanese bracket. -/
def weight (ξ : Plane) : ℝ := (Real.sqrt (1+‖ξ‖^2))^5
def power (f : Plane → ℂ) (ξ : Plane) : ℝ := ‖hat f ξ‖^2
def density (f : Plane → ℂ) (ξ : Plane) : ℝ := weight ξ * power f ξ
def energy (f : Plane → ℂ) : ℝ := ∫ ξ, density f ξ
def norm25 (f : Plane → ℂ) : ℝ := Real.sqrt (energy f)
def fourierMass (f : Plane → ℂ) : ℝ := ∫ ξ, power f ξ

def shell (N : ℝ) : Set Plane := {ξ | N/2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2*N}
def detected (N : ℝ) (f : Plane → ℂ) : ℝ := ∫ ξ, (shell N).indicator (power f) ξ

theorem weight_eq (ξ : Plane) : weight ξ = (1+‖ξ‖^2)^((5:ℝ)/2) := by
  rw [weight, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem weight_nonneg (ξ : Plane) : 0 ≤ weight ξ := by unfold weight; positivity
theorem power_nonneg (f : Plane → ℂ) (ξ : Plane) : 0 ≤ power f ξ := sq_nonneg _
theorem density_nonneg (f : Plane → ℂ) (ξ : Plane) : 0 ≤ density f ξ :=
  mul_nonneg (weight_nonneg _) (power_nonneg _ _)

theorem power_le (f : Plane → ℂ) (ξ : Plane) : power f ξ ≤ density f ξ := by
  apply le_mul_of_one_le_left (power_nonneg _ _)
  apply one_le_pow₀
  simpa only [Real.sqrt_one] using
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖ξ‖) : (1:ℝ) ≤ 1+‖ξ‖^2)

theorem radial_le (ξ : Plane) : ‖ξ‖^5 ≤ weight ξ := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [Real.sqrt_sq (norm_nonneg ξ)] using
    Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one : ‖ξ‖^2 ≤ 1+‖ξ‖^2)

theorem measurable_shell (N : ℝ) : MeasurableSet (shell N) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)

theorem weight_translate (x y : Plane) {N : ℝ} (hN : 1 ≤ N) (hy : ‖y‖ = N) :
    weight (x+y) ≤ 32 * N^5 * weight x := by
  have hn := zero_le_one.trans hN
  have h : Real.sqrt (1+‖x+y‖^2) ≤ 2*N*Real.sqrt (1+‖x‖^2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
    rw [hy] at ht
    have hs : 1 ≤ N^2 := one_le_pow₀ hN
    nlinarith [sq_nonneg (‖x‖-N), mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg ‖x‖)]
  unfold weight
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 5).trans_eq ?_
  rw [mul_pow, mul_pow]
  norm_num

theorem mean_bounds (a b : ℂ) :
    ‖(a+b)/2‖^2 ≤ (‖a‖^2 + ‖b‖^2)/2 ∧
    ‖a‖^2 ≤ 8 * ‖(a+b)/2‖^2 + 2 * ‖b‖^2 := by
  have ht := norm_sub_le (a+b) b
  rw [add_sub_cancel_right] at ht
  rw [norm_div, Complex.norm_ofNat]
  constructor
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2,
      sq_nonneg (‖a‖-‖b‖)]
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖a+b‖-‖b‖)]

theorem density_translate {f : Plane → ℂ} (hf : Integrable f)
    {w : Plane} {N : ℝ} (hN : 1 ≤ N) (hw : ‖w‖ = N) (ξ : Plane) :
    density (cosine w f) ξ ≤ 16*N^5 * (density f (ξ-w) + density f (ξ+w)) := by
  have h₁ : weight ξ ≤ 32*N^5 * weight (ξ-w) := by
    simpa only [sub_add_cancel] using weight_translate (ξ-w) w hN hw
  have h₂ : weight ξ ≤ 32*N^5 * weight (ξ+w) := by
    simpa only [add_neg_cancel_right] using
      weight_translate (ξ+w) (-w) hN (by rw [norm_neg, hw])
  have hm : power (cosine w f) ξ ≤ (power f (ξ-w)+power f (ξ+w))/2 := by
    unfold power
    rw [hat_cosine hf]
    exact (mean_bounds _ _).1
  refine (mul_le_mul_of_nonneg_left hm (weight_nonneg _)).trans ?_
  calc
    _ = (weight ξ * power f (ξ-w) + weight ξ * power f (ξ+w))/2 := by ring
    _ ≤ (32*N^5 * weight (ξ-w) * power f (ξ-w) +
          32*N^5 * weight (ξ+w) * power f (ξ+w))/2 :=
        div_le_div_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_right h₁ (power_nonneg _ _))
          (mul_le_mul_of_nonneg_right h₂ (power_nonneg _ _))) (by norm_num)
    _ = _ := by unfold density; ring

/-- A frequency close to +w lies in the shell and is far from −w. -/
theorem separated {w ξ : Plane} {N : ℝ} (hw : ‖w‖ = N) (h : ‖ξ-w‖ < N/2) :
    ξ ∈ shell N ∧ N ≤ ‖ξ+w‖ := by
  have hl := norm_sub_norm_le w ξ
  rw [norm_sub_rev, hw] at hl
  have hu := norm_sub_norm_le ξ w
  rw [hw] at hu
  have ht := norm_sub_le (ξ+w) (ξ-w)
  rw [show (ξ+w) - (ξ-w) = (2 : ℝ) • w by rw [two_smul]; abel,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), hw] at ht
  have hn : 0 ≤ N := hw ▸ norm_nonneg w
  change (N/2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2*N) ∧ _
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Interference is not discarded. Away from +w the weighted tail pays
for the translated mass. Near +w the −w copy is itself in its tail. -/
theorem detection_pointwise {f : Plane → ℂ} (hf : Integrable f)
    {w : Plane} {N : ℝ} (hw : ‖w‖ = N) (ξ : Plane) :
    N^5 * power f (ξ-w) ≤
      8*N^5 * (shell N).indicator (power (cosine w f)) ξ +
      32 * density f (ξ-w) + 2 * density f (ξ+w) := by
  have hn : 0 ≤ N := hw ▸ norm_nonneg w
  have hpos : 0 ≤ (shell N).indicator (power (cosine w f)) ξ := by
    by_cases hmem : ξ ∈ shell N
    · rw [indicator_of_mem hmem]
      exact power_nonneg _ _
    · rw [indicator_of_notMem hmem]
  by_cases ht : ‖ξ-w‖ < N/2
  · obtain ⟨he,hfar⟩ := separated hw ht
    rw [indicator_of_mem he]
    have hl : N^5 * power f (ξ+w) ≤ density f (ξ+w) :=
      mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hn hfar 5).trans (radial_le _))
        (power_nonneg _ _)
    have hm : power f (ξ-w) ≤ 8 * power (cosine w f) ξ + 2 * power f (ξ+w) := by
      unfold power
      rw [hat_cosine hf]
      exact (mean_bounds _ _).2
    refine (mul_le_mul_of_nonneg_left hm (pow_nonneg hn 5)).trans ?_
    calc
      _ = 8*N^5 * power (cosine w f) ξ + 2 * (N^5 * power f (ξ+w)) := by ring
      _ ≤ _ := add_le_add
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (density_nonneg _ _)))
        (mul_le_mul_of_nonneg_left hl (by norm_num))
  · have hl : (N/2)^5 * power f (ξ-w) ≤ density f (ξ-w) :=
      mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) (le_of_not_gt ht) 5).trans (radial_le _))
        (power_nonneg _ _)
    calc
      _ = 32 * ((N/2)^5 * power f (ξ-w)) := by ring
      _ ≤ 32 * density f (ξ-w) := mul_le_mul_of_nonneg_left hl (by norm_num)
      _ ≤ _ := (le_add_of_nonneg_left (mul_nonneg (by positivity : 0 ≤ 8*N^5) hpos)).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (density_nonneg _ _)))

/-- Real Lebesgue measure on the plane is invariant under every translation. -/
theorem translate_integral {g : Plane → ℝ} (hg : Integrable g) (w : Plane) :
    Integrable (fun ξ => g (ξ+w)) ∧ (∫ ξ, g (ξ+w)) = ∫ ξ, g ξ := by
  have hm : MeasurePreserving (fun ξ : Plane => ξ+w) volume volume :=
    measurePreserving_add_right volume w
  have hi : Integrable g (Measure.map (fun ξ : Plane => ξ+w) volume) := by
    rw [hm.map_eq]
    exact hg
  refine ⟨hi.comp_measurable hm.measurable, ?_⟩
  rw [← integral_map hm.measurable.aemeasurable hi.aestronglyMeasurable, hm.map_eq]

theorem subtract_integral {g : Plane → ℝ} (hg : Integrable g) (w : Plane) :
    Integrable (fun ξ => g (ξ-w)) ∧ (∫ ξ, g (ξ-w)) = ∫ ξ, g ξ := by
  simpa only [sub_eq_add_neg] using translate_integral hg (-w)

theorem power_integrable {f : Plane → ℂ} (hf : Integrable f)
    (hw : Integrable (density f)) : Integrable (power f) := by
  have hc : Continuous (power f) := by
    unfold power
    exact (hat_continuous hf).norm.pow 2
  refine hw.mono' hc.aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (power_nonneg _ _)]
  exact power_le _ _

theorem cosine_energy {f : Plane → ℂ} (hf : Integrable f) (he : Integrable (density f))
    {w : Plane} {N : ℝ} (hN : 1 ≤ N) (hw : ‖w‖ = N) :
    Integrable (density (cosine w f)) ∧ energy (cosine w f) ≤ 32*N^5 * energy f := by
  obtain ⟨hm,hm'⟩ := subtract_integral he w
  obtain ⟨hp,hp'⟩ := translate_integral he w
  have hb := (hm.add hp).const_mul (16*N^5)
  have hc : Continuous (density (cosine w f)) := by
    have hh := hat_continuous (cosine_integrable hf w)
    unfold density weight power
    fun_prop
  have hi : Integrable (density (cosine w f)) := by
    refine hb.mono' hc.aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _ _)]
    exact density_translate hf hN hw ξ
  refine ⟨hi, (integral_mono hi hb (density_translate hf hN hw)).trans_eq ?_⟩
  change (∫ ξ, 16*N^5 * (density f (ξ-w) + density f (ξ+w))) = _
  rw [integral_const_mul, integral_add hm hp, hm', hp']
  unfold energy
  ring

theorem shell_integrable {f : Plane → ℂ} (hf : Integrable f)
    (he : Integrable (density f)) (N : ℝ) :
    Integrable ((shell N).indicator (power f)) :=
  (power_integrable hf he).indicator (measurable_shell N)

/-- A quantitative lower detection estimate at every real frequency N≥1.
The additive defect is bounded by the fixed H^(5/2) energy of f. -/
theorem detection_energy {f : Plane → ℂ} (hf : Integrable f) (he : Integrable (density f))
    {w : Plane} {N : ℝ} (hN : 1 ≤ N) (hw : ‖w‖ = N) :
    N^5 * fourierMass f ≤ 8*N^5 * detected N (cosine w f) + 34 * energy f := by
  obtain ⟨h₀,h₀'⟩ := subtract_integral (power_integrable hf he) w
  obtain ⟨hm,hm'⟩ := subtract_integral he w
  obtain ⟨hp,hp'⟩ := translate_integral he w
  have hs := shell_integrable (cosine_integrable hf w) (cosine_energy hf he hN hw).1 N
  have h₁ := hs.const_mul (8*N^5)
  have h₂ := hm.const_mul 32
  have h₃ := hp.const_mul 2
  have h := integral_mono (h₀.const_mul (N^5)) ((h₁.add h₂).add h₃)
    (detection_pointwise hf hw)
  change (∫ ξ, N^5 * power f (ξ-w)) ≤
      ∫ ξ, (8*N^5 * (shell N).indicator (power (cosine w f)) ξ +
        32 * density f (ξ-w)) + 2 * density f (ξ+w) at h
  have h₁₂ : Integrable (fun ξ => 8*N^5 * (shell N).indicator (power (cosine w f)) ξ +
      32 * density f (ξ-w)) := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, h₀', hm', hp'] at h
  unfold detected fourierMass energy
  exact h.trans_eq (by ring)

theorem shell_lower {f : Plane → ℂ} (hf : Integrable f) (he : Integrable (density f))
    {w : Plane} {N : ℝ} (hN : 1 ≤ N) (hw : ‖w‖ = N)
    (ht : 68 * energy f ≤ N^5 * fourierMass f) :
    fourierMass f / 16 ≤ detected N (cosine w f) := by
  have hp := zero_lt_one.trans_le hN
  apply le_of_mul_le_mul_left _ (pow_pos hp 5)
  linarith [detection_energy hf he hN hw]

theorem scale_power (a : ℝ) (f : Plane → ℂ) (ξ : Plane) :
    power (scaleProfile a f) ξ = a^2 * power f ξ := by
  unfold power
  rw [hat_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem scale_density (a : ℝ) (f : Plane → ℂ) :
    density (scaleProfile a f) = fun ξ => a^2 * density f ξ := by
  funext ξ
  unfold density
  rw [scale_power]
  ring

theorem scale_energy (a : ℝ) (f : Plane → ℂ) :
    energy (scaleProfile a f) = a^2 * energy f := by
  unfold energy
  rw [scale_density, integral_const_mul]

theorem scale_detection (a N : ℝ) (f : Plane → ℂ) :
    detected N (scaleProfile a f) = a^2 * detected N f := by
  have he : (shell N).indicator (power (scaleProfile a f)) =
      fun ξ => a^2 * (shell N).indicator (power f) ξ := by
    funext ξ
    by_cases h : ξ ∈ shell N
    · rw [indicator_of_mem h, indicator_of_mem h, scale_power]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  unfold detected
  rw [he, integral_const_mul]

/-- Simultaneous prior bound and detection for arbitrary amplitude.
The loss is N^5 in squared energy, with no substitution of H³ for H^(5/2). -/
theorem modulated_profile {f : Plane → ℂ}
    (hf : Integrable f) (he : Integrable (density f))
    {w : Plane} {N : ℝ} (hN : 1 ≤ N) (hw : ‖w‖ = N)
    (ht : 68 * energy f ≤ N^5 * fourierMass f) (a : ℝ) :
    let g := scaleProfile a (cosine w f)
    Integrable (density g) ∧ energy g ≤ 32*a^2*N^5 * energy f ∧
      a^2 * fourierMass f / 16 ≤ detected N g := by
  obtain ⟨hfin,hupper⟩ := cosine_energy hf he hN hw
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [scale_density]
    exact hfin.const_mul _
  · rw [scale_energy]
    exact (mul_le_mul_of_nonneg_left hupper (sq_nonneg a)).trans_eq (by ring)
  · rw [scale_detection]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (shell_lower hf he hN hw ht) (sq_nonneg a)


#print axioms phase_norm
#print axioms phase_continuous
#print axioms cosine_split
#print axioms support_inherited
#print axioms compact_modulation
#print axioms regular_modulation
#print axioms modulate_integrable
#print axioms cosine_integrable
#print axioms character_identity
#print axioms hat_continuous
#print axioms hat_shift
#print axioms hat_cosine
#print axioms hat_scale
#print axioms weight_eq
#print axioms weight_nonneg
#print axioms power_nonneg
#print axioms density_nonneg
#print axioms power_le
#print axioms radial_le
#print axioms measurable_shell
#print axioms weight_translate
#print axioms mean_bounds
#print axioms density_translate
#print axioms separated
#print axioms detection_pointwise
#print axioms translate_integral
#print axioms subtract_integral
#print axioms power_integrable
#print axioms cosine_energy
#print axioms shell_integrable
#print axioms detection_energy
#print axioms shell_lower
#print axioms scale_power
#print axioms scale_density
#print axioms scale_energy
#print axioms scale_detection
#print axioms modulated_profile

end Helmholtz.Instability.Profile
end
