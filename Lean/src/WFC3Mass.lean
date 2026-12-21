import Helmholtz.Data

/-! TeX 2242–2248. The ripple uses a real scale N, not an integer.
The nonzero limit comes from the non-oscillating half of the square. -/
noncomputable section
open Filter MeasureTheory Helmholtz.Data
open scoped Real Topology FourierTransform
namespace Helmholtz.Instability.Strip

private def waveVector (N : ℝ) : Plane := (N / π) • EuclideanSpace.single (1 : Fin 2) (1:ℝ)

private theorem waveVector_escape : Tendsto waveVector atTop (cocompact Plane) := by
  rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  have h : Tendsto (fun N : ℝ => N / π) atTop atTop :=
    tendsto_id.atTop_div_const Real.pi_pos
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN
  simp [waveVector,norm_smul,Real.norm_of_nonneg (div_nonneg hN Real.pi_pos.le)]

private theorem waveVector_phase (N : ℝ) (z : Plane) (v : ℝ) :
    ((𝐞 (-(inner ℝ z (waveVector N))) • (v:ℂ) : ℂ)).re =
      Real.cos (2*(N*z 1)) * v := by
  rw [Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re]
  have he : inner ℝ z (waveVector N) = N / π * z 1 := by
    rw [waveVector,real_inner_smul_right,real_inner_comm]
    simp [EuclideanSpace.inner_single_left]
  rw [he,show 2 * π * -(N / π * z 1) = -(2*(N*z 1)) by
    field_simp [Real.pi_ne_zero],Real.cos_neg]

theorem oscillating_integral {f : Plane → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun N : ℝ => ∫ z : Plane, Real.cos (2*(N*z 1)) * f z) atTop (𝓝 0) := by
  let g (N : ℝ) (z : Plane) : ℂ := 𝐞 (-(inner ℝ z (waveVector N))) • (f z:ℂ)
  have he : Tendsto (fun N => ∫ z : Plane, g N z) atTop (𝓝 0) :=
    (tendsto_integral_exp_inner_smul_cocompact (fun z => (f z:ℂ))).comp waveVector_escape
  have h := (Complex.continuous_re.tendsto _).comp he
  rw [Complex.zero_re] at h
  refine h.congr (fun N => ?_)
  have hg : Integrable (g N) volume := by
    have hgc : Continuous (g N) := by
      unfold g
      exact (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
        (Complex.continuous_ofReal.comp hc)
    apply hgc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hs
    intro z hz
    apply subset_tsupport f
    change f z ≠ 0
    intro hf
    exact hz (by simp [g,hf])
  change (∫ z, g N z).re = _
  rw [← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm hg]
  exact integral_congr_ae (Eventually.of_forall fun z => waveVector_phase N z (f z))

theorem mass_limit {χ : Plane → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ) :
    Tendsto (fun N : ℝ => ∫ z : Plane, (χ z * Real.cos (N*z 1))^2)
      atTop (𝓝 ((∫ z : Plane, (χ z)^2)/2)) := by
  have hc' : Continuous (fun z => (χ z)^2) := hc.pow 2
  have hs' : HasCompactSupport (fun z => (χ z)^2) := hs.comp_left (g:=fun x => x^2) (by simp)
  have h := ((oscillating_integral hc' hs').const_add (∫ z : Plane, (χ z)^2)).div_const 2
  rw [add_zero] at h
  refine h.congr fun N => ?_
  have hu : Integrable (fun z : Plane => Real.cos (2*(N*z 1)) * (χ z)^2) volume := by
    have hv : Continuous (fun z : Plane => Real.cos (2*(N*z 1))) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_const.mul
        (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous))
    exact (hv.mul hc').integrable_of_hasCompactSupport hs'.mul_left
  rw [← integral_add (hc'.integrable_of_hasCompactSupport hs') hu,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [Real.cos_two_mul]
  ring

theorem mass_lower {χ : Plane → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    {z : Plane} (hz : χ z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop,
      c^2 ≤ ∫ x : Plane, (χ x * Real.cos (N*x 1))^2 := by
  have hc' : Continuous (fun z => (χ z)^2) := hc.pow 2
  have hs' : HasCompactSupport (fun z => (χ z)^2) := hs.comp_left (g:=fun x => x^2) (by simp)
  have he := integral_pos_of_integrable_nonneg_nonzero (μ:=volume)
    hc' (hc'.integrable_of_hasCompactSupport hs') (fun _ => sq_nonneg _) (pow_ne_zero 2 hz)
  let e := ∫ x : Plane, (χ x)^2
  have hp : 0 < e := he
  refine ⟨Real.sqrt (e/4),by positivity,?_⟩
  rw [Real.sq_sqrt (by positivity)]
  exact (mass_limit hc hs).eventually (le_mem_nhds (by linarith : e/4 < e/2))

#print axioms oscillating_integral
#print axioms mass_limit
#print axioms mass_lower
end Helmholtz.Instability.Strip
end
