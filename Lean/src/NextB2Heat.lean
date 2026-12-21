import NextB2Endpoints
import Helmholtz.P1S5Gauss
import Helmholtz.P1S5RieszState

/-! A constructive low/high splitting of real L¹∩L² data. It is
important to split in the full plane: the frequency cutoff does
not preserve the unit disk and the Schur estimates are global. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel
open Helmholtz.P1S5Riesz (gauss gauss_integrable gauss_fourier kernel_pos)
open MeasureTheory Filter FourierTransform
open scoped Real Convolution
set_option maxHeartbeats 1600000

def heat (s : ℝ) (x : Plane) := Real.exp s/2 * P1S5Riesz.kernel s x

def smoothWeight (s : ℝ) (ξ : Plane) :=
  Real.exp (-(π*‖ξ‖^2)*(Real.exp (-s))^2)

theorem heat_int (s : ℝ) : Integrable (heat s) := by
  have h : Integrable (P1S5Riesz.kernel s) := by
    simpa only [gauss,Complex.ofReal_re] using! (gauss_integrable s).re
  exact h.const_mul _

theorem heat_bound (s : ℝ) : Bound (heat s) (fun x y => heat s (x-y)) := by
  have h (x : Plane) : 0 ≤ heat s x :=
    mul_nonneg (by positivity) (kernel_pos s x).le
  exact ⟨h,fun x y => by unfold heat P1S5Riesz.kernel;rw [norm_sub_rev],heat_int s,
    by unfold Function.uncurry heat P1S5Riesz.kernel;fun_prop,
    fun x y _ => (abs_of_nonneg (h (x-y))).le⟩

theorem heat_hat (s : ℝ) (ξ : Plane) :
    𝓕 (fun z => (heat s z:ℂ)) ξ = (smoothWeight s ξ:ℂ) := by
  calc
    _ = ((Real.exp s/2:ℝ):ℂ) * 𝓕 (gauss s) ξ := by
      rw [Real.fourier_eq',Real.fourier_eq',← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [heat,Complex.ofReal_mul,gauss,smul_eq_mul]
      ring
    _ = _ := by
      rw [gauss_fourier,gauss,← Complex.ofReal_mul]
      unfold P1S5Riesz.kernel smoothWeight
      congr 1
      rw [Real.exp_neg]
      have he := Real.exp_pos s
      field_simp

theorem smooth_hat {v : Contrast} (hv : Integrable (⇑v) volume) (s : ℝ) :
    ∀ᵐ ξ ∂volume, freq ((heat_bound s).act v) ξ = freq v ξ * (smoothWeight s ξ:ℂ) := by
  let u := (heat_bound s).act v
  have h : liftR u =ᵐ[volume]
      ((liftR v) ⋆[ContinuousLinearMap.mul ℂ ℂ,volume] fun x => (heat s x:ℂ)) := by
    filter_upwards [(heat_bound s).ae v] with z hz
    change ((u z : ℝ):ℂ) = _
    rw [show u z = _ from hz,raw,convolution_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with y
    simp [liftR,mul_comm]
  filter_upwards [lift_fourier ((heat_bound s).l1 hv),lift_fourier hv] with ξ hu hf
  rw [hu,hf,Real.fourier_congr_ae h,← heat_hat]
  exact Real.fourier_mul_convolution_eq (lift_integrable hv) (heat_int s).ofReal ξ

def ratioHeat (t : ℝ) (ξ : Plane) := π*‖ξ‖^2/t^2

theorem split_heat {v : Contrast} (hv : Integrable (⇑v) volume) {t : ℝ} (ht : t ≠ 0) :
    ∃ u : Contrast, Integrable (⇑u) volume ∧ Integrable (⇑(v-u)) volume ∧
      ∀ᵐ ξ ∂volume, freq u ξ = freq v ξ * (Real.exp (-ratioHeat t ξ):ℂ) ∧
        freq (v-u) ξ = freq v ξ * ((1 - Real.exp (-ratioHeat t ξ):ℝ):ℂ) := by
  let s := Real.log |t|
  let u := (heat_bound s).act v
  have hu : Integrable (⇑u) volume := (heat_bound s).l1 hv
  refine ⟨u,hu,(hv.sub hu).congr (Lp.coeFn_sub v u).symm,?_⟩
  have he := P1S5Gain.freq_minus v u
  filter_upwards [smooth_hat hv s,Lp.coeFn_sub (freq v) (freq u)] with ξ hx hy
  have h : smoothWeight s ξ = Real.exp (-ratioHeat t ξ) := by
    rw [smoothWeight,ratioHeat,Real.exp_neg,Real.exp_log (abs_pos.mpr ht),inv_pow,sq_abs,
      div_eq_mul_inv,neg_mul]
  change freq u ξ = _ at hx
  rw [h] at hx
  refine ⟨hx,?_⟩
  rw [he,hy,Pi.sub_apply,hx,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end Helmholtz.Simple.Upper.HalfOrder
end
