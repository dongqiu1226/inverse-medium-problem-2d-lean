import GeArcFresnel

/-! A half-plane extension of the complex Gaussian identity. The
multiplier x/(1+x²) removes the singularity of the usual integration
by parts at x=0. One integrable majorant then works all the way to
the imaginary axis, including both signs of the phase. -/
noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc.GaussianB8
open Set Filter MeasureTheory
open scoped Real Topology
set_option maxHeartbeats 2500000

def wave (z : ℂ) (x : ℝ) := Complex.exp (-z*(x:ℂ)^2)
def g (x : ℝ) := x / (1+x^2)
def dg (x : ℝ) := (1-x^2) / (1+x^2)^2
def w (z : ℂ) (x : ℝ) :=
  ((dg x:ℂ) + 2*z*((1+x^2)⁻¹ : ℝ)) * wave z x
def boundary (z : ℂ) (x : ℝ) := (g x : ℂ)*wave z x
def mass (z : ℂ) := ∫ x : ℝ, w z x
def test (M x : ℝ) := (1+2*M) * (1+x^2)⁻¹

theorem wave_cont (z : ℂ) : Continuous (wave z) := by
  unfold wave
  fun_prop

theorem w_cont (z : ℂ) : Continuous (w z) := by
  have hn (x : ℝ) : 1+x^2 ≠ 0 := by positivity
  unfold w dg wave
  fun_prop (disch := simp [hn, pow_ne_zero])

theorem norm_wave {z : ℂ} (hz : 0 ≤ z.re) (x : ℝ) : ‖wave z x‖ ≤ 1 := by
  rw [wave,norm_cexp_neg_mul_sq,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (sq_nonneg _)

theorem dg_bound (x : ℝ) : |dg x| ≤ (1+x^2)⁻¹ := by
  have hp : 0 < 1 + x^2 := by positivity
  rw [dg,abs_div,abs_of_pos (sq_pos_of_pos hp),← one_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) hp).mpr
  rw [one_mul,sq (1+x^2)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by nlinarith⟩) hp.le

theorem w_bound {z : ℂ} {M : ℝ} (hz : 0 ≤ z.re) (hM : ‖z‖ ≤ M) (x : ℝ) :
    ‖w z x‖ ≤ test M x := by
  rw [w,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_wave hz x)).trans ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (1+x^2)⁻¹),show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [test,add_mul,one_mul]
  exact add_le_add (dg_bound x) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM (by norm_num)) (by positivity))

theorem test_int (M : ℝ) : Integrable (test M) :=
  integrable_inv_one_add_sq.const_mul _

theorem w_int {z : ℂ} (hz : 0 ≤ z.re) : Integrable (w z) :=
  (test_int ‖z‖).mono' (w_cont z).aestronglyMeasurable
    (ae_of_all _ (w_bound hz le_rfl))

theorem mass_lim {z : ℂ} {f : ℝ → ℂ} (hf : Tendsto f (𝓝[>] 0) (𝓝 z))
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ (f r).re) :
    Tendsto (fun r => mass (f r)) (𝓝[>] 0) (𝓝 (mass z)) := by
  refine tendsto_integral_filter_of_dominated_convergence (F:=fun r => w (f r))
    (f:=w z) (test (‖z‖+1)) (Eventually.of_forall fun r => (w_cont (f r)).aestronglyMeasurable)
    ?_ (test_int _) ?_
  · filter_upwards [hp,hf.norm.eventually (gt_mem_nhds (by linarith : ‖z‖ < ‖z‖+1))]
      with r hr hr'
    exact ae_of_all _ (w_bound hr (le_of_lt hr'))
  · refine ae_of_all _ fun x => ?_
    have hc : Continuous (fun a : ℂ => w a x) := by unfold w wave; fun_prop
    exact (hc.tendsto z).comp hf

theorem diff_wave (z : ℂ) (x : ℝ) :
    HasDerivAt (wave z) ((-2*z*(x:ℂ))*wave z x) x := by
  have hi : HasDerivAt (fun y : ℝ => (y:ℂ)) (1:ℂ) x := by
    simpa using! (Complex.ofRealCLM.hasFDerivAt (x:=x)).hasDerivAt
  refine (((hi.pow 2).const_mul (-z)).cexp).congr_deriv ?_
  unfold wave
  norm_num
  <;> ring

theorem diff_g (x : ℝ) : HasDerivAt g (dg x) x := by
  have h := hasDerivAt_id' x
  refine (h.div ((h.pow 2).const_add 1) (show 1+x^2 ≠ 0 by positivity)).congr_deriv ?_
  unfold dg
  norm_num
  <;> ring

theorem diff_boundary (z : ℂ) (x : ℝ) :
    HasDerivAt (boundary z) (w z x - 2*z*wave z x) x := by
  have h : HasDerivAt (fun y => (g y:ℂ)) (dg x:ℂ) x :=
    (diff_g x).ofReal_comp
  refine (h.mul (diff_wave z x)).congr_deriv ?_
  have hd : (1:ℂ)+(x:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show (1:ℝ)+x^2 ≠ 0 by positivity)
  unfold g w
  push_cast
  field_simp
  <;> ring

theorem boundary_lim {z : ℂ} (hz : 0 ≤ z.re) :
    Tendsto (boundary z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero (𝕜:=ℝ))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [boundary,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_wave hz x)).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,g,abs_of_pos (by positivity),← one_div]
  exact (div_le_div_iff₀ (by positivity) hx).mpr (by nlinarith)

theorem integral_lim {z : ℂ} (hz : 0 ≤ z.re) (hn : z ≠ 0) :
    Tendsto (fun b : ℝ => ∫ x in -b..b, wave z x) atTop (𝓝 (mass z/(2*z))) := by
  have hneg : Tendsto (fun b : ℝ => boundary z (-b)) atTop (𝓝 0) := by
    have h := (boundary_lim hz).neg
    rw [neg_zero] at h
    exact h.congr' (Eventually.of_forall fun x => by simp [boundary,g,wave]; ring)
  have hmass : Tendsto (fun b : ℝ => ∫ x in -b..b, w z x) atTop (𝓝 (mass z)) :=
    intervalIntegral_tendsto_integral (w_int hz) tendsto_neg_atTop_atBot tendsto_id
  have ht := (hmass.sub ((boundary_lim hz).sub hneg)).div_const (2*z)
  simp only [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun b => ?_)
  change ((∫ x in -b..b, w z x) - (boundary z b - boundary z (-b))) / (2*z) = (∫ x in -b..b, wave z x)
  have hi : IntervalIntegrable (w z) volume (-b) b := (w_cont z).intervalIntegrable (-b) b
  have hj : IntervalIntegrable (fun x => 2*z*wave z x) volume (-b) b := ((wave_cont z).const_mul (2*z)).intervalIntegrable (-b) b
  have he : (∫ x in -b..b, w z x - 2*z*wave z x) = boundary z b - boundary z (-b) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => diff_boundary z x) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul] at he
  rw [← he]
  field_simp
  <;> ring

theorem damped {z : ℂ} (hz : 0 < z.re) :
    mass z / (2*z) = ((π:ℂ)/z) ^ (1/2:ℂ) := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have h : Tendsto (fun b : ℝ => ∫ x in -b..b, wave z x) atTop
      (𝓝 (∫ x : ℝ, wave z x)) :=
    intervalIntegral_tendsto_integral (integrable_cexp_neg_mul_sq hz)
      tendsto_neg_atTop_atBot tendsto_id
  exact (tendsto_nhds_unique (integral_lim hz.le hn) h).trans (integral_gaussian_complex hz)

theorem boundary_value {z : ℂ} (hz : z.re = 0) (hn : z ≠ 0)
    (hslit : (π:ℂ)/z ∈ Complex.slitPlane) :
    mass z / (2*z) = ((π:ℂ)/z) ^ (1/2:ℂ) := by
  let f := fun t : ℝ => (t:ℂ)+z
  have hf : Tendsto f (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous f := by unfold f; fun_prop
    simpa [f] using (h.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < (f t).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [f,hz] using (show 0 < t from ht)
  have hv := (mass_lim hf (hp.mono fun _ ht => ht.le)).div (hf.const_mul 2)
    (mul_ne_zero (by norm_num) hn)
  have hw : Tendsto (fun t => ((π:ℂ)/(f t))^(1/2:ℂ)) (𝓝[>] (0:ℝ))
      (𝓝 (((π:ℂ)/z)^(1/2:ℂ))) :=
    (continuousAt_cpow_const (b:=1/2) hslit).tendsto.comp (tendsto_const_nhds.div hf hn)
  exact tendsto_nhds_unique (hv.congr' (hp.mono fun _ ht => damped ht)) hw

theorem phase_value {κ : ℝ} (hk : κ ≠ 0) :
    mass (-(rate κ/2)) / (2*(-(rate κ/2))) = leading κ := by
  let z := -(rate κ/2)
  let a := 2*π/|κ|
  let y := ((κ/|κ| : ℝ):ℂ)*Complex.I
  have ha : 0 < a := by unfold a; positivity
  have hy : y ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (div_ne_zero hk (abs_pos.mpr hk).ne')) Complex.I_ne_zero
  have hn : z ≠ 0 := by unfold z rate; simp [hk]
  have hz : z.re = 0 := by simp [z,rate]
  have harg : Complex.log y = (((κ/|κ| * π/2:ℝ):ℂ)*Complex.I) := by
    unfold y
    rcases lt_or_gt_of_ne hk with hk' | hk'
    · rw [abs_of_neg hk',div_neg,div_self hk]
      simp [Complex.log_neg_I]; ring
    rw [abs_of_pos hk',div_self hk]
    simp [Complex.log_I]
  have he : (π:ℂ)/z = (a:ℂ)*y := by
    apply (div_eq_iff hn).mpr
    have hh : ((|κ|:ℝ):ℂ)^2 = (κ:ℂ)^2 := by exact_mod_cast sq_abs κ
    have hn' : ((|κ|:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr hk).ne'
    unfold a y z rate
    push_cast
    field_simp
    <;> ring_nf
    <;> simp [hh,Complex.I_sq]
    <;> ring
  have hs : (π:ℂ)/z ∈ Complex.slitPlane := by
    rw [he]
    right
    have hy' : y.im ≠ 0 := by
      simpa [y] using (div_ne_zero hk (abs_pos.mpr hk).ne')
    rw [Complex.im_ofReal_mul]
    exact mul_ne_zero ha.ne' hy'
  change mass z / (2*z) = _
  rw [boundary_value hz hn hs,he,
    Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hy),
    Complex.log_ofReal_mul ha hy,harg,add_mul,Complex.exp_add]
  change _ = (Real.sqrt a:ℂ) * _
  congr 1
  · rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),Complex.ofReal_log ha.le]
    push_cast <;> rfl
  congr 1
  push_cast
  ring

theorem fresnel_limit : FresnelLimit := by
  intro κ hk
  have hn : -(rate κ/2) ≠ 0 := by simp [rate,hk]
  have hz : 0 ≤ (-(rate κ/2)).re := by simp [rate]
  have ht := integral_lim hz hn
  rw [phase_value hk] at ht
  simpa only [fresnel,quad,wave,neg_neg] using ht

#print axioms fresnel_limit
end Helmholtz.Simple.FiniteMorse.RealArc.GaussianB8
end
