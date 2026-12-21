import ScOffGap

/-!
Lemma 4.3, lines 913–914 and 944. Integration by parts in t
at the operator level. The commutation is proved using the
spectral multiplication formulas. Each step contributes h
and the off-window inverse, including its energy weight.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


def fullDrive (U : ℝ → Op) (h E T : ℝ) («ω» : ℝ → ℝ) (f : Signal) :=
  ∫ t in -T..T, cutDrive U h E «ω» f t

def fullWave (U : ℝ → Op) (h E T : ℝ) («ω» : ℝ → ℝ) (f : Signal) :=
  ∫ t in -T..T, cutWave U h E «ω» f t

def timeJet : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, «ω» => «ω»
  | j+1, «ω» => timeJet j (deriv «ω»)

def timeCost (T : ℝ) («ω» : ℝ → ℝ) := ∫ t in -T..T, |«ω» t|

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {p : Ω → ℝ} {Λ h E T κ : ℝ}
variable {Q R : Op} {U : ℝ → Op} {«ω» : ℝ → ℝ} {f : Signal}

theorem full_equation
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ p Λ f) (hw : ContDiff ℝ 1 «ω»)
    (hm : «ω» (-T) = 0) (ht : «ω» T = 0) (E : ℝ) :
    shifted Q E (fullDrive U h E T «ω» f) = fullWave U h E T (deriv «ω») f := by
  obtain ⟨hc,hs⟩ := cut_continuous ev clip hΛ hf hw E
  have hj : Continuous (fun t => shifted Q E (cutDrive U h E «ω» f t)) := (shifted Q E).continuous.comp hc
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -T) (b := T) (fun t _ ↦ cut_derivative ev clip hΛ hf hw E t)
    ((hs.sub hj).intervalIntegrable _ _)
  have hu : cutWave U h E «ω» f (-T) = 0 := by simp [cutWave,hm]
  have hv : cutWave U h E «ω» f T = 0 := by simp [cutWave,ht]
  rw [hu,hv,sub_self,intervalIntegral.integral_sub (hs.intervalIntegrable _ _)
    (hj.intervalIntegrable _ _),sub_eq_zero] at hd
  rw [fullDrive,oriented_comm _ (hc.intervalIntegrable _ _)]
  exact hd.symm

theorem shifted_drive (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q)
    («ω» : ℝ → ℝ) (f : Signal) (t : ℝ) :
    shifted Q E (cutDrive U h E «ω» f t) = cutDrive U h E «ω» (shifted Q E f) t := by
  rw [shifted_at,shifted_at]
  have hq : Q (U t f) = U t (Q f) := multiplier_commutes clip (ev t) f
  unfold cutDrive drive wave
  simp only [map_smul,hq,map_sub,smul_sub,smul_smul]
  module

theorem full_drive_step
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hr : Mult Φ (gapInverse p E κ) R) (hk : 0 < κ)
    (hf : Away Φ p Λ E κ f) (hw : ContDiff ℝ 1 «ω»)
    (hm : «ω» (-T) = 0) (ht : «ω» T = 0) :
    fullDrive U h E T «ω» f = fullWave U h E T (deriv «ω») (R f) := by
  have hb := away_preserved hr hf
  have hc := (cut_continuous ev clip hΛ hb.1 hw E).1
  have hx := full_equation ev clip hΛ hb.1 hw hm ht E
  rw [fullDrive,oriented_comm _ (hc.intervalIntegrable _ _)] at hx
  simp_rw [shifted_drive ev clip «ω» (R f),gap_equation clip hr hk hf] at hx
  exact hx


theorem full_norm_scale (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ p Λ f) (hw : Continuous «ω») (hh : 0 < h) (E T : ℝ) :
    ‖fullWave U h E T «ω» f‖ = h*‖fullDrive U h E T «ω» f‖ := by
  let S := (-rate 1 h) • identityOp
  have hc : Continuous (cutWave U h E «ω» f) :=
    (Complex.continuous_ofReal.comp hw).smul (continuous_iff_continuousAt.mpr
      (fun t ↦ (undamped_derivative ev clip hΛ hf E t).continuousAt))
  have he : S (fullWave U h E T «ω» f) = fullDrive U h E T «ω» f := by
    rw [fullWave,oriented_comm _ (hc.intervalIntegrable _ _),fullDrive]
    have hq (t : ℝ) : S (cutWave U h E «ω» f t) = cutDrive U h E «ω» f t :=
      smul_comm (-rate 1 h) («ω» t : ℂ) _
    simp_rw [hq]
  rw [← he]
  change ‖fullWave U h E T «ω» f‖ = h * ‖(-rate 1 h) • fullWave U h E T «ω» f‖
  rw [norm_smul,rate_norm (by norm_num : |(1:ℝ)| = 1) hh,← mul_assoc,
    mul_inv_cancel₀ hh.ne',one_mul]

theorem full_norm_direct (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ p Λ f) (hw : Continuous «ω») (hh : 0 < h)
    (ht : 0 ≤ T) (E : ℝ) :
    ‖fullDrive U h E T «ω» f‖ ≤ timeCost T «ω» * h⁻¹ * ‖f‖ := by
  have he (t : ℝ) : ‖cutDrive U h E «ω» f t‖ = |«ω» t| * (h⁻¹*‖f‖) := by
    rw [cutDrive,drive,wave,norm_smul,norm_smul,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,rate_norm (by norm_num : |(1:ℝ)| = 1) hh,
      damp_norm (by norm_num : |(1:ℝ)| = 1),phase_preserves_norm ev]
    simp
  have hT : -T ≤ T := by linarith
  rw [fullDrive,timeCost,intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [he]
  rw [integral_mul_const,mul_assoc]

theorem time_cost_nonneg (ht : 0 ≤ T) («ω» : ℝ → ℝ) : 0 ≤ timeCost T «ω» := by
  rw [timeCost,intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  exact integral_nonneg (fun _ ↦ abs_nonneg _)

def VanishesAt («ω» : ℝ → ℝ) (t : ℝ) := «ω» =ᶠ[𝓝 t] (fun _ ↦ (0:ℝ))

theorem vanishing_value (hv : VanishesAt «ω» T) : «ω» T = 0 := by
  unfold VanishesAt at hv
  exact hv.eq_of_nhds

theorem vanishing_derivative (hv : VanishesAt «ω» T) : VanishesAt (deriv «ω») T := by
  unfold VanishesAt at *
  filter_upwards [eventually_eventually_nhds.mpr hv] with t ht
  exact ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ht).deriv

theorem off_drive
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hr : Mult Φ (gapInverse p E κ) R) (hk : 0 < κ)
    (hn : ‖R‖ ≤ (κ*(1+|E|))⁻¹)
    (hf : Away Φ p Λ E κ f) (hw : ContDiff ℝ ∞ «ω»)
    (hh : 0 < h) (ht : 0 ≤ T) (hm : VanishesAt «ω» (-T)) (hp : VanishesAt «ω» T)
    (n : ℕ) :
    ‖fullDrive U h E T «ω» f‖ ≤ timeCost T (timeJet n «ω») *
      h⁻¹ * (h*(κ*(1+|E|))⁻¹)^n * ‖f‖ := by
  induction n generalizing f «ω» with
  | zero =>
    simpa [timeJet] using full_norm_direct ev clip hΛ hf.1 hw.continuous hh ht E
  | succ n ih =>
    have hb := away_preserved hr hf
    have hd : ContDiff ℝ ∞ (deriv «ω») :=
      (hw.fderiv_right (by simp) : ContDiff ℝ ∞ (fderiv ℝ «ω»)).clm_apply contDiff_const
    rw [full_drive_step ev clip hΛ hr hk hf (hw.of_le (by simp))
      (vanishing_value hm) (vanishing_value hp),
      full_norm_scale ev clip hΛ hb.1 hd.continuous hh]
    have hu := ih hb hd (vanishing_derivative hm) (vanishing_derivative hp)
    have hcost := time_cost_nonneg ht (timeJet n (deriv «ω»))
    refine (mul_le_mul_of_nonneg_left (hu.trans
      (mul_le_mul_of_nonneg_left (energy_op_bound hn f) (by positivity))) hh.le).trans_eq ?_
    rw [timeJet,pow_succ _ n]
    ring

#print axioms full_equation
#print axioms shifted_drive
#print axioms full_drive_step
#print axioms full_norm_scale
#print axioms full_norm_direct
#print axioms time_cost_nonneg
#print axioms vanishing_value
#print axioms vanishing_derivative
#print axioms off_drive

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
