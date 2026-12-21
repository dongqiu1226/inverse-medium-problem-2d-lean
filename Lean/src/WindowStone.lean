import WindowDynamics

/-!
Section 4, Lemmas 4.2–4.3. Spectral jump and finite-time resolvent formula
on the physical L² space. Class C application of the spectral model.
The source line range is pending comparison with the manuscript.

Sign convention: pole σ k ε = k + iσε, U(t) = exp(-iσtP/h).
All resolvents in this file are evaluated at ε > 0. No outgoing boundary
value, limiting absorption estimate or large-time decay is assumed.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open MeasureTheory
open scoped ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {k ε σ h Λ : ℝ}

def pole (σ k ε : ℝ) : ℂ := (k : ℂ) + ((σ * ε : ℝ) : ℂ) * Complex.I

def symbol (E : Ω → ℝ) (σ k ε : ℝ) (x : Ω) : ℂ :=
  ((E x : ℂ) - pole σ k ε)⁻¹

def poisson (ε a : ℝ) : ℝ := ε / (Real.pi * (a^2 + ε^2))

def jumpScale : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹

def jump (Rp Rm : Op) (f : Signal) : Signal :=
  jumpScale • (Rp f - Rm f)

theorem pole_distance (hσ : |σ| = 1) (he : 0 < ε) (a k : ℝ) :
    ε ≤ ‖(a : ℂ) - pole σ k ε‖ := by
  have hi : ((a : ℂ) - pole σ k ε).im = -(σ*ε) := by
    simp [pole, Complex.mul_im]
  calc
    _ = |((a : ℂ) - pole σ k ε).im| := by
      rw [hi, abs_neg, abs_mul, hσ, one_mul, abs_of_pos he]
    _ ≤ _ := Complex.abs_im_le_norm _

theorem denominator_ne (hσ : |σ| = 1) (he : 0 < ε) (a k : ℝ) :
    (a : ℂ) - pole σ k ε ≠ 0 :=
  norm_pos_iff.mp (he.trans_le (pole_distance hσ he a k))

theorem resolvent_norm {R : Op} (hσ : |σ| = 1) (he : 0 < ε)
    (rep : Mult Φ (symbol E σ k ε) R) : ‖R‖ ≤ ε⁻¹ := by
  refine mult_bound rep (inv_nonneg.mpr he.le) ?_
  intro x
  rw [symbol, norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le he (pole_distance hσ he (E x) k)

theorem multiplier_commutes {a b : Ω → ℂ} {A B : Op}
    (ha : Mult Φ a A) (hb : Mult Φ b B) (f : Signal) :
    A (B f) = B (A f) := by
  apply Φ.injective
  apply Lp.ext
  filter_upwards [ha (B f), hb (A f), ha f, hb f] with x hx hy hu hv
  rw [hx, hy, hu, hv]
  ring

theorem band_map {b : Ω → ℂ} {B : Op} (hb : Mult Φ b B)
    {f : Signal} (hf : InBand Φ E Λ f) : InBand Φ E Λ (B f) := by
  unfold InBand at hf ⊢
  filter_upwards [hb f, hf] with x hx hy
  intro hs
  rw [hx, hy hs, mul_zero]

/-- The unbounded spectral variable is replaced by Q only after checking
the band condition on the prepared state. -/
theorem resolvent_equation {R Q : Op} (hσ : |σ| = 1) (he : 0 < ε)
    (rep : Mult Φ (symbol E σ k ε) R) (clip : Mult Φ (clipped E Λ) Q)
    {f : Signal} (hf : InBand Φ E Λ f) :
    Q (R f) = f + pole σ k ε • R f := by
  apply Φ.injective
  apply Lp.ext
  rw [map_add, map_smul]
  unfold InBand at hf
  filter_upwards [clip (R f), rep f, hf,
    Lp.coeFn_add (Φ f) (pole σ k ε • Φ (R f)),
    Lp.coeFn_smul (pole σ k ε) (Φ (R f))] with x hq hr hz ha hs
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hq, hr]
  by_cases hx : |E x| ≤ Λ
  · rw [clipped, if_pos hx, symbol, ← sub_eq_iff_eq_add, ← sub_mul,
      ← mul_assoc, mul_inv_cancel₀ (denominator_ne hσ he (E x) k), one_mul]
  · simp [hz (lt_of_not_ge hx)]

/-- The two boundary signs are both required for the normalized jump. -/
theorem jump_scalar (he : 0 < ε) (a k : ℝ) :
    jumpScale * (((a : ℂ) - pole 1 k ε)⁻¹ - ((a : ℂ) - pole (-1) k ε)⁻¹) =
      (poisson ε (a-k) : ℂ) := by
  let p := (a : ℂ) - pole 1 k ε
  let m := (a : ℂ) - pole (-1) k ε
  have hp : p ≠ 0 := denominator_ne (σ := 1) (by norm_num) he a k
  have hm : m ≠ 0 := denominator_ne (σ := -1) (by norm_num) he a k
  have hs : p⁻¹ - m⁻¹ = (m-p)/(p*m) := by
    field_simp [hp,hm] <;> ring
  have hd : m-p = 2 * (ε : ℂ) * Complex.I := by
    unfold p m pole
    push_cast
    ring
  have hprod : p*m = ((((a-k)^2 + ε^2 : ℝ)) : ℂ) := by
    calc
      _ = (((a-k : ℝ) : ℂ))^2 - (ε : ℂ)^2 * Complex.I^2 := by
        unfold p m pole
        push_cast
        ring
      _ = _ := by rw [Complex.I_sq]; push_cast; ring
  change jumpScale * (p⁻¹ - m⁻¹) = _
  rw [hs,hd,hprod,jumpScale,poisson]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh : ((((a-k)^2 + ε^2 : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (show (a-k)^2 + ε^2 ≠ 0 by positivity)
  rw [Complex.ofReal_div, Complex.ofReal_mul]
  field_simp [hπ, Complex.I_ne_zero, hh] <;> ring

theorem jump_rep {Rp Rm : Op} (he : 0 < ε)
    (pos : Mult Φ (symbol E 1 k ε) Rp) (neg : Mult Φ (symbol E (-1) k ε) Rm)
    (f : Signal) :
    ∀ᵐ x ∂μ, Φ (jump Rp Rm f) x = (poisson ε (E x-k) : ℂ) * Φ f x := by
  rw [jump, map_smul, map_sub]
  filter_upwards [Lp.coeFn_smul jumpScale (Φ (Rp f) - Φ (Rm f)),
    Lp.coeFn_sub (Φ (Rp f)) (Φ (Rm f)), pos f, neg f] with x hs hd hp hm
  rw [hs, Pi.smul_apply, smul_eq_mul, hd, Pi.sub_apply, hp, hm, ← sub_mul,
    ← mul_assoc, ← jump_scalar he] <;> rfl

/-- Exact Poisson representation as an integrable complex pairing. -/
theorem jump_pair {Rp Rm : Op} (he : 0 < ε)
    (pos : Mult Φ (symbol E 1 k ε) Rp) (neg : Mult Φ (symbol E (-1) k ε) Rm)
    (f g : Signal) :
    Integrable (fun x => (poisson ε (E x-k) : ℂ) * Φ f x * conj (Φ g x)) μ ∧
    inner ℂ g (jump Rp Rm f) =
      ∫ x, (poisson ε (E x-k) : ℂ) * Φ f x * conj (Φ g x) ∂μ := by
  have heq : (fun x => inner ℂ (Φ g x) (Φ (jump Rp Rm f) x)) =ᵐ[μ]
      fun x => (poisson ε (E x-k) : ℂ) * Φ f x * conj (Φ g x) := by
    filter_upwards [jump_rep he pos neg f] with x hx
    change Φ (jump Rp Rm f) x * conj (Φ g x) = _
    rw [hx]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (Φ g) (Φ (jump Rp Rm f))).congr heq, ?_⟩
  rw [← Φ.inner_map_map g (jump Rp Rm f), L2.inner_def]
  exact integral_congr_ae heq


/-! Damped time evolution. The pointwise forcing already contains
the signed factor iσ/h. This convention keeps both time intervals positive. -/

def damp (σ h k ε t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (-rate σ h * pole σ k ε))

def wave (U : ℝ → Op) (σ h k ε : ℝ) (f : Signal) (t : ℝ) : Signal :=
  damp σ h k ε t • U t f

def drive (U : ℝ → Op) (σ h k ε : ℝ) (f : Signal) (t : ℝ) : Signal :=
  (-rate σ h) • wave U σ h k ε f t

def timePiece (U : ℝ → Op) (σ h k ε a b : ℝ) (f : Signal) : Signal :=
  ∫ t in a..b, drive U σ h k ε f t

theorem damp_norm (hσ : |σ| = 1) (h k ε t : ℝ) :
    ‖damp σ h k ε t‖ = Real.exp (-(ε*t/h)) := by
  have hsq : σ*σ = 1 := by
    rw [← sq, ← sq_abs, hσ, one_pow]
  have hre : (-rate σ h * pole σ k ε).re = -(ε/h) := by
    calc
      _ = -(σ*σ*ε/h) := by
        simp [rate, pole, Complex.mul_re, Complex.mul_im] <;> ring
      _ = _ := by rw [hsq, one_mul]
  rw [damp, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre]
  congr 1
  ring

theorem rate_norm (hσ : |σ| = 1) (hh : 0 < h) : ‖-rate σ h‖ = h⁻¹ := by
  rw [norm_neg, rate, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_neg, hσ, abs_of_pos hh, one_div]

theorem damp_derivative (σ h k ε t : ℝ) :
    HasDerivAt (damp σ h k ε)
      (damp σ h k ε t * (-rate σ h * pole σ k ε)) t := by
  have ho : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
  have hd := (ho.mul_const (-rate σ h * pole σ k ε)).cexp
  simpa only [one_mul, damp] using! hd

variable {U : ℝ → Op} {R Q : Op}

theorem drive_continuous
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    {f : Signal} (hf : InBand Φ E Λ f) (k ε : ℝ) :
    Continuous (drive U σ h k ε f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (continuousAt_const (y := -rate σ h)).smul
    ((damp_derivative σ h k ε t).continuousAt.smul
      (band_evolves ev clip hΛ hf t).2.2.continuousAt)

/-- The cancellation is exact on a band, with no generator estimate
other than the previously proved differentiation of the spectral phase. -/
theorem wave_derivative (hσ : |σ| = 1) (he : 0 < ε)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (rep : Mult Φ (symbol E σ k ε) R)
    {f : Signal} (hf : InBand Φ E Λ f) (t : ℝ) :
    HasDerivAt (wave U σ h k ε (R f)) (-drive U σ h k ε f t) t := by
  obtain ⟨_, hg, hd⟩ := band_evolves ev clip hΛ (band_map rep hf) t
  have heq : Q (U t (R f)) = U t f + pole σ k ε • U t (R f) := by
    rw [multiplier_commutes (ev t) rep f]
    exact resolvent_equation hσ he rep clip (evolution_preserves_band ev hf t)
  rw [hg, heq] at hd
  have hp := (damp_derivative σ h k ε t).smul hd
  unfold wave
  convert hp using 1 <;> try rfl
  unfold drive wave
  simp only [smul_add, smul_smul, neg_smul]
  module

/-- An exact finite time formula at positive imaginary part. -/
theorem finite_time (hσ : |σ| = 1) (he : 0 < ε)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (rep : Mult Φ (symbol E σ k ε) R)
    {f : Signal} (hf : InBand Φ E Λ f) (T : ℝ) :
    R f = timePiece U σ h k ε 0 T f + wave U σ h k ε (R f) T := by
  have hd : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (wave U σ h k ε (R f)) (-drive U σ h k ε f t) t :=
    fun t _ => wave_derivative hσ he ev clip hΛ rep hf t
  have hi : IntervalIntegrable (fun t => -drive U σ h k ε f t) volume 0 T :=
    (drive_continuous ev clip hΛ hf k ε).neg.intervalIntegrable _ _
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hzero : wave U σ h k ε (R f) 0 = R f := by
    simp [wave, damp, evolution_zero ev]
  rw [intervalIntegral.integral_neg, hzero] at hft
  change -timePiece U σ h k ε 0 T f = wave U σ h k ε (R f) T - R f at hft
  have hdiff := congrArg Neg.neg hft
  rw [neg_neg, neg_sub] at hdiff
  rw [hdiff, sub_add_cancel]

/-- The crude tail diverges as ε tends to zero at fixed T. This bound
cannot justify dropping that tail in a pointwise limiting absorption claim. -/
theorem finite_tail (hσ : |σ| = 1) (he : 0 < ε)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (rep : Mult Φ (symbol E σ k ε) R)
    {f : Signal} (hf : InBand Φ E Λ f) (T : ℝ) :
    ‖R f - timePiece U σ h k ε 0 T f‖ ≤
      Real.exp (-(ε*T/h)) * ε⁻¹ * ‖f‖ := by
  have hid := finite_time hσ he ev clip hΛ rep hf T
  have hsub : R f - timePiece U σ h k ε 0 T f = wave U σ h k ε (R f) T :=
    sub_eq_iff_eq_add.mpr (hid.trans (add_comm _ _))
  rw [hsub, wave, norm_smul, damp_norm hσ, evolution_norm ev, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((R.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (resolvent_norm hσ he rep) (norm_nonneg _)))
    (Real.exp_pos _).le

theorem finite_jump {Up Um : ℝ → Op} {Rp Rm : Op} (he : 0 < ε)
    (evp : ∀ t, Mult Φ (phase E (1*t) h) (Up t))
    (evm : ∀ t, Mult Φ (phase E (-1*t) h) (Um t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (pos : Mult Φ (symbol E 1 k ε) Rp) (neg : Mult Φ (symbol E (-1) k ε) Rm)
    {f : Signal} (hf : InBand Φ E Λ f) (T : ℝ) :
    jump Rp Rm f =
      jumpScale • (timePiece Up 1 h k ε 0 T f - timePiece Um (-1) h k ε 0 T f) +
      jumpScale • (wave Up 1 h k ε (Rp f) T - wave Um (-1) h k ε (Rm f) T) := by
  have hp := finite_time (σ := 1) (by norm_num) he evp clip hΛ pos hf T
  have hm := finite_time (σ := -1) (by norm_num) he evm clip hΛ neg hf T
  unfold jump
  rw [← smul_add]
  apply congrArg (jumpScale • ·)
  calc
    _ = (timePiece Up 1 h k ε 0 T f + wave Up 1 h k ε (Rp f) T) -
        (timePiece Um (-1) h k ε 0 T f + wave Um (-1) h k ε (Rm f) T) :=
      congrArg₂ (· - ·) hp hm
    _ = _ := by abel

#print axioms pole_distance
#print axioms denominator_ne
#print axioms resolvent_norm
#print axioms multiplier_commutes
#print axioms band_map
#print axioms resolvent_equation
#print axioms jump_scalar
#print axioms jump_rep
#print axioms jump_pair
#print axioms damp_norm
#print axioms rate_norm
#print axioms damp_derivative
#print axioms drive_continuous
#print axioms wave_derivative
#print axioms finite_time
#print axioms finite_tail
#print axioms finite_jump

end Helmholtz.Nontrapping.WindowCommutators.Stone
end
