import Helmholtz.GrafDensity

/- The normalized incident-wave operator on the actual angular L² space.
The disk measure ν may be any finite restriction of planar measure. -/
noncomputable section
namespace Helmholtz.Continuation.GrafDensity
open MeasureTheory Helmholtz.Bessel Filter AddCircle
open scoped Real Topology

abbrev Angle := AddCircle (2 * π)
local instance twoPiPos : Fact (0 < 2 * π) := ⟨by positivity⟩
abbrev σ : Measure Angle := AddCircle.haarAddCircle
abbrev Density := Lp ℂ 2 σ
abbrev basis (n : ℤ) : Density := fourierLp 2 n

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem basis_orthonormal : Orthonormal ℂ basis := orthonormal_fourier

def plane (k : ℝ) (x : ℂ) (t : Angle) : ℂ :=
  Complex.exp (((k * (x.re * (fourier 1 t).re + x.im * (fourier 1 t).im) : ℝ) : ℂ) *
    Complex.I)

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem plane_norm (k : ℝ) (x : ℂ) (t : Angle) : ‖plane k x t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem plane_continuous (k : ℝ) (x : ℂ) : Continuous (plane k x) := by
  unfold plane
  fun_prop

def incident (k : ℝ) (g : Density) (x : ℂ) := ∫ t, plane k x t * g t ∂σ

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem plane_integrable (k : ℝ) (g : Density) (x : ℂ) :
    Integrable (fun t => plane k x t * g t) σ := by
  refine ((Lp.memLp g).integrable (by norm_num)).norm.mono'
    ((plane_continuous k x).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards with t
  rw [norm_mul, plane_norm, one_mul]

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem incident_continuous (k : ℝ) (g : Density) : Continuous (incident k g) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := σ) (F := fun y t => plane k y t * g t) (f := fun t => plane k x t * g t)
    (fun t => ‖g t‖)
    (Eventually.of_forall fun y => (plane_integrable k g y).aestronglyMeasurable)
    ?_ ((Lp.memLp g).integrable (by norm_num)).norm ?_
  · exact Eventually.of_forall fun y => Eventually.of_forall fun t => by
      rw [norm_mul, plane_norm, one_mul]
  · filter_upwards with t
    have h : Continuous (fun y => plane k y t * g t) := by
      unfold plane
      fun_prop
    exact h.tendsto x

variable (ν : Measure ℂ) [IsFiniteMeasure ν]

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem incident_memLp (k : ℝ) (g : Density) : MemLp (incident k g) 2 ν := by
  apply MemLp.of_bound (incident_continuous k g).aestronglyMeasurable (∫ t, ‖g t‖ ∂σ)
  filter_upwards with x
  refine norm_integral_le_of_norm_le ((Lp.memLp g).integrable (by norm_num)).norm ?_
  filter_upwards with t
  rw [norm_mul, plane_norm, one_mul]

def herglotz (k : ℝ) : Density →ₗ[ℂ] Lp ℂ 2 ν where
  toFun g := (incident_memLp ν k g).toLp _
  map_add' g h := by
    apply Lp.ext
    filter_upwards [(incident_memLp ν k (g+h)).coeFn_toLp,
      Lp.coeFn_add ((incident_memLp ν k g).toLp _) ((incident_memLp ν k h).toLp _),
      (incident_memLp ν k g).coeFn_toLp, (incident_memLp ν k h).coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, incident, incident, incident,
      ← integral_add (plane_integrable k g x) (plane_integrable k h x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add g h] with t ht
    rw [ht, Pi.add_apply, mul_add]
  map_smul' c g := by
    change (incident_memLp ν k (c • g)).toLp _ = c • (incident_memLp ν k g).toLp _
    apply Lp.ext
    filter_upwards [(incident_memLp ν k (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((incident_memLp ν k g).toLp _),
      (incident_memLp ν k g).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul, incident, incident, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c g] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul]
    ring

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem angular_character (n : ℤ) (t : ℝ) :
    fourier n (t : Angle) = Complex.exp ((n : ℂ) * t * Complex.I) := by
  rw [fourier_coe_apply]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  congr 1
  push_cast
  field_simp
  <;> ring

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem plane_polar (k : ℝ) (x : ℂ) (t : ℝ) :
    plane k x (t : Angle) =
      Complex.exp ((((k*‖x‖) * Real.cos (t - x.arg) : ℝ) : ℂ) * Complex.I) := by
  have hp : fourier 1 (t : Angle) = Complex.exp (t * Complex.I) := by
    rw [angular_character, Int.cast_one, one_mul]
  have he : Complex.exp (t * Complex.I) = Real.cos t + Real.sin t * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h : k * (x.re * Real.cos t + x.im * Real.sin t) =
      (k*‖x‖) * Real.cos (t - x.arg) := by
    rw [Real.cos_sub, ← Complex.norm_mul_cos_arg x, ← Complex.norm_mul_sin_arg x]
    ring
  simp only [plane, hp, he, Complex.add_re, Complex.add_im, Complex.mul_I_re,
    Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add, h]

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem herglotz_basis (k : ℝ) (j : ℕ) (s : Bool) :
    ∀ᵐ x ∂ν, herglotz ν k (basis (frequency j s)) x =
      Complex.I ^ j * J j (k * ‖x‖) * oscillator j s x.arg := by
  let n := frequency j s
  filter_upwards [(incident_memLp ν k (basis n)).coeFn_toLp] with x hx
  change ((incident_memLp ν k (basis n)).toLp _) x = _
  rw [hx, ← incident_monomial]
  have hcoeff : incident k (basis n) x = fourierCoeff (plane k x) (-n) := by
    rw [incident, fourierCoeff, neg_neg]
    apply integral_congr_ae
    filter_upwards [coeFn_fourierLp (T := 2*π) 2 n] with t ht
    change plane k x t * (fourierLp (T := 2*π) 2 n) t = _
    rw [ht, smul_eq_mul, mul_comm]
  rw [hcoeff, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, neg_neg, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, one_div, div_eq_mul_inv, mul_comm]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [angular_character, plane_polar, smul_eq_mul, mul_comm]

#print axioms basis_orthonormal
#print axioms plane_norm
#print axioms plane_continuous
#print axioms plane_integrable
#print axioms incident_continuous
#print axioms incident_memLp
#print axioms angular_character
#print axioms plane_polar
#print axioms herglotz_basis
end Helmholtz.Continuation.GrafDensity
end
