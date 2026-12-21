import Helmholtz.Bessel
import Helmholtz.P1Arc
import Helmholtz.P1S6Herglotz

/-! Section 6, lines 2281–2295 and 2490–2503, C. Plane waves with
unnormalized arc measure. The Gram kernel is 2π J₀, not J₀. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def unitAngle : C(Angle,ℂ) :=
  ⟨fun t => (AddCircle.toCircle t:ℂ),continuous_subtype_val.comp AddCircle.continuous_toCircle⟩

def planePhase (k : ℝ) (x : ℂ) (t : Angle) :=
  Complex.exp (((k*(x.re*(unitAngle t).re + x.im*(unitAngle t).im):ℝ):ℂ)*Complex.I)

def planeRows (k : ℝ) : C(ℂ,C(Angle,ℂ)) :=
  ContinuousMap.curry (⟨fun xt => planePhase k xt.1 xt.2,by unfold planePhase; fun_prop⟩ :
    C(ℂ × Angle,ℂ))

theorem phase_unit (k : ℝ) (x : ℂ) (t : Angle) : ‖planePhase k x t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_sub (k : ℝ) (x y : ℂ) (t : Angle) :
    planePhase k x t * conj (planePhase k y t) = planePhase k (x-y) t := by
  unfold planePhase
  rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,← Complex.exp_add]
  congr 1
  simp only [Complex.sub_re,Complex.sub_im]
  push_cast
  ring

theorem phase_polar (k : ℝ) (x : ℂ) (t : ℝ) :
    planePhase k x (az t) =
      Complex.exp ((((k*‖x‖)*Real.cos (t-x.arg):ℝ):ℂ)*Complex.I) := by
  have hd : unitAngle (az t) = Complex.exp (t * Complex.I) := by
    change (AddCircle.toCircle (t:Angle):ℂ) = _
    rw [AddCircle.toCircle_apply_mk,div_self (by positivity),one_mul,Circle.coe_exp]
  have h : k*(x.re*Real.cos t + x.im*Real.sin t) = (k*‖x‖)*Real.cos (t-x.arg) := by
    rw [Real.cos_sub,← Complex.norm_mul_cos_arg x, ← Complex.norm_mul_sin_arg x]
    ring
  rw [planePhase,hd,Complex.exp_mul_I (t:ℂ),← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add,h]

theorem phase_integral (k : ℝ) (x : ℂ) :
    (∫ t, planePhase k x t ∂arc) = ((2*π:ℝ):ℂ) * Bessel.J 0 (k*‖x‖) := by
  have h := Bessel.jacobi_anger 0 (k*‖x‖) x.arg
  simp only [Int.cast_zero,zero_mul,Complex.exp_zero,mul_one,zpow_zero,one_mul] at h
  rw [div_eq_iff (by exact_mod_cast (by positivity : (2*π:ℝ) ≠ 0))] at h
  rw [mul_comm ((2*π:ℝ):ℂ),← h]
  change (∫ t : Angle, planePhase k x t) = _
  rw [← AddCircle.intervalIntegral_preimage _ 0,zero_add]
  exact intervalIntegral.integral_congr (fun t _ => phase_polar k x t)

def incidence (k : ℝ) : C(ℂ,Waves arc) :=
  ⟨fun x => embed arc (star (planeRows k x)),
    (embed arc).continuous.comp (planeRows k).continuous.star⟩

theorem incidence_ae (k : ℝ) (x : ℂ) :
    (incidence k x : Angle → ℂ) =ᵐ[arc] fun t => conj (planePhase k x t) :=
  embed_ae arc (star (planeRows k x))

theorem incidence_integral (k : ℝ) (x : ℂ) (g : Waves arc) :
    inner ℂ (incidence k x) g = ∫ t, planePhase k x t * g t ∂arc := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [incidence_ae k x] with t ht
  rw [ht]
  simp [RCLike.inner_apply,mul_comm]

theorem incidence_gram (k : ℝ) (x y : ℂ) :
    inner ℂ (incidence k x) (incidence k y) =
      ((2*π:ℝ):ℂ) * Bessel.J 0 (k*‖x-y‖) := by
  rw [incidence_integral,← phase_integral]
  apply integral_congr_ae
  filter_upwards [incidence_ae k y] with t ht
  rw [ht,phase_sub]

theorem incidence_norm (k : ℝ) (x : ℂ) : ‖incidence k x‖^2 = 2*π := by
  change ‖embed arc (star (planeRows k x))‖^2 = _
  rw [embed_energy]
  have he (t : Angle) : ‖star (planeRows k x) t‖^2 = 1 := by
    rw [ContinuousMap.star_apply,norm_star]
    exact (congrArg (fun r : ℝ => r^2) (phase_unit k x t)).trans (one_pow _)
  simp_rw [he]
  rw [integral_const,smul_eq_mul,mul_one,arc_mass]

#print axioms phase_unit
#print axioms phase_sub
#print axioms phase_polar
#print axioms phase_integral
#print axioms incidence_ae
#print axioms incidence_integral
#print axioms incidence_gram
#print axioms incidence_norm
end Helmholtz.Instability.P1HS
