import CoTimeMass

/- Lemma 4.5 (1049–1057), eqs. density, time and rapid. The factor
2π in the measured incident variable and the factor 4πh² in the
spectral density are distinct. Intermediate rows use dθ. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

def timeWeight (h E : ℝ) (ω : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (((t*E/h:ℝ):ℂ)*Complex.I) * (ω t:ℂ)

def kernelTimeIntegral (h E T : ℝ) (ω : ℝ → ℝ) (W : ℝ → ℂ) :=
  ∫ t in -T..T, timeWeight h E ω t * W t

theorem timeWeight_norm (h E : ℝ) (ω : ℝ → ℝ) (t : ℝ) :
    ‖timeWeight h E ω t‖ = |ω t| := by
  simp [timeWeight,norm_mul,Complex.norm_exp]

theorem kernel_integral_bound {h E T C D : ℝ} {ω : ℝ → ℝ} {W : ℝ → ℂ}
    (hh : 0 < h) (ht : 0 ≤ T) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hint : IntervalIntegrable (fun t => timeWeight h E ω t * W t) volume (-T) T)
    (hω : ∀ t ∈ Icc (-T) T, |ω t| ≤ D)
    (hW : ∀ t ∈ Icc (-T) T, ‖W t‖ ≤ C*diagMass h t) :
    ‖kernelTimeIntegral h E T ω W‖ ≤ (D*C)*(2/h) := by
  have ht' : -T ≤ T := by linarith
  have hi : IntervalIntegrable (fun t => D*C * diagMass h t) volume (-T) T :=
    ((diagMass_cont hh).intervalIntegrable (-T) T).const_mul (D*C)
  have hle (t : ℝ) (hu : t ∈ Icc (-T) T) :
      ‖timeWeight h E ω t * W t‖ ≤ D*C * diagMass h t := by
    rw [norm_mul,timeWeight_norm,mul_assoc]
    exact mul_le_mul (hω t hu) (hW t hu) (norm_nonneg _) hd
  unfold kernelTimeIntegral
  apply (intervalIntegral.norm_integral_le_integral_norm ht').trans
  apply (intervalIntegral.integral_mono_on ht' hint.norm hi hle).trans
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (diagMass_integral hh ht) (by positivity)

def smoothCap (C D F : ℝ) := 8*Real.pi*D*C + 8*Real.pi^2*F

theorem diagonal_to_mass {h M C D F : ℝ} {I R S : ℂ}
    (hh : 0 < h) (hsmall : h ≤ 1) (hm : 0 ≤ M) (hf : 0 ≤ F)
    (hI : ‖I‖ ≤ (D*C)*(2/h)) (hR : ‖R‖ ≤ F)
    (hstone : S = I / ((2*Real.pi*h:ℝ):ℂ) + R)
    (hjump : ((M:ℂ)) = ((8*Real.pi^2*h^2:ℝ):ℂ)*S) :
    M ≤ smoothCap C D F := by
  have hp := Real.pi_pos
  have he : M = (8*Real.pi^2*h^2)*‖S‖ := by
    have hnorm := congrArg norm hjump
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hm,abs_of_pos (by positivity : 0 < 8*Real.pi^2*h^2)] at hnorm
    exact hnorm
  have hb : ‖S‖ ≤ ((D*C)*(2/h))/(2*Real.pi*h)+F := by
    rw [hstone]
    apply (norm_add_le _ _).trans
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*Real.pi*h)]
    exact add_le_add (div_le_div_of_nonneg_right hI (by positivity)) hR
  rw [he]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8*Real.pi^2*h^2)).trans
  have heq : 8*Real.pi^2*h^2 * ((D*C)*(2/h)/(2*Real.pi*h)+F) =
      8*Real.pi*D*C + 8*Real.pi^2*F*h^2 := by field_simp <;> ring
  rw [heq,smoothCap]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
    (by nlinarith : h^2 ≤ 1))

theorem localized_mass {h E T C D F τ M : ℝ} {W : ℝ → ℂ} {ω : ℝ → ℝ} {S R : ℂ}
    (hh : 0 < h) (hsmall : h ≤ 1) (ht : 0 ≤ T)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : 0 ≤ F) (hm : 0 ≤ M)
    (hint : IntervalIntegrable (fun t => timeWeight h E ω t * W t) volume (-T) T)
    (hω : ∀ t ∈ Icc (-T) T, |ω t| ≤ D)
    (hadj : ∀ t, W (-t) = conj (W t))
    (hshort : ∀ t : ℝ, |t| ≤ τ →
      ‖W t * W (-t)‖ ≤ C^2 * ((h⁻¹)^4 * ((1+|t|/h)^4)⁻¹))
    (hlong : ∀ t ∈ Icc (-T) T, τ ≤ |t| → ‖W t‖ ≤ C/(1+T)^2)
    (hstone : S = kernelTimeIntegral h E T ω W / ((2*Real.pi*h:ℝ):ℂ) + R)
    (hR : ‖R‖ ≤ F)
    (hjump : (M:ℂ) = ((8*Real.pi^2*h^2:ℝ):ℂ)*S) :
    M ≤ smoothCap C D F := by
  refine diagonal_to_mass hh hsmall hm hf
    (kernel_integral_bound hh ht hc hd hint hω ?_) hR hstone hjump
  intro t hu
  rcases le_total |t| τ with hs|hl
  · exact rapid_diagonal hh hc (hadj t) (hshort t hs)
  apply (hlong t hu hl).trans
  rw [diagMass,← mul_div_assoc,mul_one]
  have ha : |t| ≤ T := abs_le.mpr hu
  exact div_le_div_of_nonneg_left hc (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add hsmall ha) 2)

#print axioms timeWeight_norm
#print axioms kernel_integral_bound
#print axioms diagonal_to_mass
#print axioms localized_mass
end Helmholtz.Paper.SmoothRows
end
