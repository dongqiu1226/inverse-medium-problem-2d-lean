import CubicJets

/-!
Appendix B.1, vertical Fourier differentiation for the estimates used
at lines 2913–2925. Classification C. The proof differentiates a translated
amplitude, not the Fourier variable. Both the original and the translated
integrals have the normalization of hat.
-/

noncomputable section
namespace Helmholtz.Concentration.Lines
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

namespace VerticalParts

def e : Plane := !₂[0,1]

def shift (t : ℝ) (z : Plane) := z + t • e

def kernel (f : Plane → ℂ) (ξ : Plane) (t : ℝ) (z : Plane) : ℂ :=
  wave (inner ℝ z ξ) * f (shift t z)

def raw (f : Plane → ℂ) (ξ : Plane) : ℂ :=
  ∫ z : Plane, wave (inner ℝ z ξ) * f z

theorem size_pos (z : Plane) : 0 < sizeAt z := by
  unfold sizeAt
  positivity

/-- A uniform estimate on the full translation neighborhood, independent
of the base point. Only the second coordinate changes. -/
theorem size_shift {t : ℝ} (ht : |t| < 1) (z : Plane) :
    sizeAt z ≤ 2 * sizeAt (shift t z) := by
  have h₀ : shift t z 0 = z 0 := by simp [shift,e]
  have h₁ : shift t z 1 = z 1 + t := by simp [shift,e]
  have hu : |z 1| ≤ |z 1 + t| + |t| := by
    simpa only [add_sub_cancel_right,Real.norm_eq_abs] using norm_sub_le (z 1 + t) t
  unfold sizeAt
  rw [h₀,h₁]
  linarith [abs_nonneg (z 0), abs_nonneg (z 1 + t)]

def profile (B : ℝ) (z : Plane) := (16 * B) * (sizeAt z ^ 4)⁻¹

theorem profile_integrable {B : ℝ} (hB : 0 ≤ B) :
    Integrable (profile B) volume := by
  have hc : Continuous sizeAt := by unfold sizeAt; fun_prop
  have hp : Continuous (profile B) := by
    exact continuous_const.mul ((hc.pow 4).inv₀
      (fun z => pow_ne_zero 4 (size_pos z).ne'))
  let H : Plane → ℂ := fun z => (profile B z : ℂ)
  have he (z : Plane) : ‖H z‖ = profile B z := by
    have hz : 0 ≤ profile B z := by unfold profile; positivity
    rw [show H z = (profile B z : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hz]
  have hi : Integrable H volume :=
    integrable_of_decay (D := 4) (by norm_num) (Complex.continuous_ofReal.comp hp)
      (show 0 ≤ 16 * B by positivity) (fun z => (he z).le)
  exact hi.norm.congr (Eventually.of_forall he)

theorem kernel_bound {g : Plane → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ z, ‖g z‖ ≤ B * (sizeAt z ^ 4)⁻¹)
    (ξ : Plane) {t : ℝ} (ht : |t| < 1) (z : Plane) :
    ‖kernel g ξ t z‖ ≤ profile B z := by
  have hw : ‖wave (inner ℝ z ξ)‖ = 1 := by simp [wave,Complex.norm_exp]
  rw [kernel,norm_mul,hw,one_mul]
  refine (hg (shift t z)).trans ?_
  have hs := pow_le_pow_left₀ (size_pos z).le (size_shift ht z) 4
  have hx : sizeAt z ^ 4 ≤ 16 * sizeAt (shift t z) ^ 4 := by
    simpa only [mul_pow, show (2 : ℝ)^4 = 16 by norm_num] using hs
  rw [profile,← div_eq_mul_inv,← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (size_pos (shift t z)) 4) (pow_pos (size_pos z) 4)]
  calc
    _ ≤ B * (16 * sizeAt (shift t z)^4) := mul_le_mul_of_nonneg_left hx hB
    _ = _ := by ring

theorem kernel_meas {f : Plane → ℂ} (hf : Continuous f) (ξ : Plane) (t : ℝ) :
    AEStronglyMeasurable (kernel f ξ t) volume := by
  apply Continuous.aestronglyMeasurable
  unfold kernel shift wave
  fun_prop

theorem kernel_origin (f : Plane → ℂ) (ξ : Plane) :
    kernel f ξ 0 = fun z => wave (inner ℝ z ξ) * f z := by
  funext z
  simp [kernel,shift]

theorem kernel_diff {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (ξ z : Plane) (t : ℝ) :
    HasDerivAt (fun s => kernel f ξ s z) (kernel (along f e) ξ t z) t := by
  have hs : HasDerivAt (fun s => shift s z) e t := by
    simpa [shift] using ((hasDerivAt_id' t).smul_const e).const_add z
  have hh := ((hf.differentiable (by simp)) (shift t z)).hasFDerivAt.comp_hasDerivAt t hs
  simpa only [kernel,along,Function.comp_def,Pi.smul_def,smul_eq_mul] using
    hh.const_smul (wave (inner ℝ z ξ))

/-- The derivative is taken at t=0. The integrable profile bounds
the derivatives on all of (-1,1), not just at the origin. -/
theorem integral_diff {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : ∀ z, ‖f z‖ ≤ A * (sizeAt z ^ 4)⁻¹)
    (h₁ : ∀ z, ‖along f e z‖ ≤ B * (sizeAt z ^ 4)⁻¹)
    (ξ : Plane) :
    HasDerivAt (fun t : ℝ => ∫ z : Plane, kernel f ξ t z) (raw (along f e) ξ) 0 := by
  have hi : Integrable f volume :=
    integrable_of_decay (D := 4) (by norm_num) hf.continuous hA h₀
  have hzero : Integrable (kernel f ξ 0) volume := by
    rw [kernel_origin]
    exact modulated_integrable hi ξ
  have hm := kernel_meas (smooth_along hf e).continuous ξ 0
  have hb : ∀ᵐ z ∂(volume : Measure Plane), ∀ t ∈ ball (0 : ℝ) 1,
      ‖kernel (along f e) ξ t z‖ ≤ profile B z := by
    filter_upwards with z
    intro t ht
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
    exact kernel_bound hB h₁ ξ ht z
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := kernel f ξ) (F' := kernel (along f e) ξ) (x₀ := (0 : ℝ))
    (s := ball (0 : ℝ) 1) (bound := profile B) (ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun t => kernel_meas hf.continuous ξ t) hzero hm hb
    (profile_integrable hB)
    (Eventually.of_forall fun z t _ => kernel_diff hf ξ z t)
  simpa only [kernel_origin,raw] using hd.2

theorem inner_e (ξ : Plane) : inner ℝ e ξ = ξ 1 := by
  simp [e,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]

def phase (ξ : Plane) (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (Complex.I * (ξ 1 : ℂ)))

theorem wave_shift (ξ z : Plane) (t : ℝ) :
    wave (inner ℝ z ξ) = phase ξ t * wave (inner ℝ (shift t z) ξ) := by
  unfold shift phase wave
  rw [inner_add_left,real_inner_smul_left,inner_e,← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

/-- Changing variables y=z+t e produces the positive phase. The Fourier
normalization will be restored after the two derivatives are compared. -/
theorem translate (f : Plane → ℂ) (ξ : Plane) (t : ℝ) :
    (∫ z : Plane, kernel f ξ t z) = phase ξ t * raw f ξ := by
  let k := fun z : Plane => wave (inner ℝ z ξ) * f z
  have hinv : (∫ z : Plane, k (z + t • e)) = ∫ z : Plane, k z := by
    rw [integral_add_right_eq_self]
  calc
    _ = ∫ z : Plane, phase ξ t * k (z + t • e) := by
      apply integral_congr_ae
      filter_upwards with z
      unfold kernel
      rw [wave_shift ξ z t,mul_assoc] <;> rfl
    _ = _ := by rw [integral_const_mul,hinv] <;> rfl

theorem phase_diff (ξ : Plane) :
    HasDerivAt (phase ξ) (Complex.I * (ξ 1 : ℂ)) (0 : ℝ) := by
  let c := Complex.I * (ξ 1 : ℂ)
  have hl : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c (0 : ℝ) := by
    simpa [Complex.real_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const c
  have hd := ((Complex.hasDerivAt_exp (((0 : ℝ) : ℂ) * c)).hasFDerivAt.restrictScalars ℝ)
    |>.comp_hasDerivAt (0 : ℝ) hl
  unfold phase
  simpa [c,Function.comp_def] using hd

/-- Stronger complex identity before taking norms, with the sign fixed
by the negative exponential in the original definition of hat. -/
theorem hat_identity {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : ∀ z, ‖f z‖ ≤ A * (sizeAt z ^ 4)⁻¹)
    (h₁ : ∀ z, ‖along f e z‖ ≤ B * (sizeAt z ^ 4)⁻¹)
    (ξ : Plane) :
    hat (along f e) ξ = Complex.I * (ξ 1 : ℂ) * hat f ξ := by
  have hd := integral_diff hf hA hB h₀ h₁ ξ
  have he : (fun t : ℝ => ∫ z : Plane, kernel f ξ t z) =
      fun t : ℝ => phase ξ t * raw f ξ := funext (translate f ξ)
  rw [he] at hd
  have hid : raw (along f e) ξ = Complex.I * (ξ 1 : ℂ) * raw f ξ :=
    hd.unique ((phase_diff ξ).mul_const (raw f ξ))
  let c := (((2 * Real.pi : ℝ) : ℂ))⁻¹
  change c * raw (along f e) ξ = Complex.I * (ξ 1 : ℂ) * (c * raw f ξ)
  rw [hid]
  ring

end VerticalParts

/-- Appendix B.1. Integrating one vertical derivative gains a factor
|ξ₁| in the Fourier transform, including on the zero-frequency line. -/
theorem hat_vertical {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : ∀ z, ‖f z‖ ≤ A * (sizeAt z ^ 4)⁻¹)
    (h₁ : ∀ z, ‖along f (!₂[0,1] : Plane) z‖ ≤ B * (sizeAt z ^ 4)⁻¹)
    (ξ : Plane) :
    ‖hat (along f (!₂[0,1] : Plane)) ξ‖ = |ξ 1| * ‖hat f ξ‖ := by
  change ‖hat (along f VerticalParts.e) ξ‖ = _
  rw [VerticalParts.hat_identity hf hA hB h₀ h₁ ξ,norm_mul,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

#print axioms VerticalParts.size_pos
#print axioms VerticalParts.size_shift
#print axioms VerticalParts.profile_integrable
#print axioms VerticalParts.kernel_bound
#print axioms VerticalParts.kernel_meas
#print axioms VerticalParts.kernel_origin
#print axioms VerticalParts.kernel_diff
#print axioms VerticalParts.integral_diff
#print axioms VerticalParts.inner_e
#print axioms VerticalParts.wave_shift
#print axioms VerticalParts.translate
#print axioms VerticalParts.phase_diff
#print axioms VerticalParts.hat_identity
#print axioms hat_vertical

end Helmholtz.Concentration.Lines
end
