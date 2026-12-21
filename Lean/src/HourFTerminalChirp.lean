import HourFTerminalWalls
import Helmholtz.P1S6Weight

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.P1S4Actual (Pure fixedOp lift)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Local (cutoff truncate cutoff_one cutoff_zero cutoff_mult)
open Helmholtz.Interfaces (Pair Smoothing LimitUniqueness Trajectory)
open Helmholtz.ShortSymbol (Symbol)


open Helmholtz.Instability.P1Strip (Test size fourier_size)

/- A coarse estimate uniform on |t| ≤ T suffices. Interpolation
with the rapid norm uses no pointwise estimates of the wave kernel. -/
def chirp (a : ℝ) (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  Complex.exp (((a*s^2:ℝ):ℂ)*Complex.I) * f s

def slope (f : ℝ → ℂ) (s : ℝ) : ℂ := 2*(s:ℂ)*Complex.I*f s

def squaredBand (χ : ℝ → ℝ) (s : ℝ) : ℂ := χ (s^2)

variable {χ : ℝ → ℝ} {f g : ℝ → ℂ}

theorem squared_test (H : Profile χ) : Test (squaredBand χ) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (H.smooth.comp (contDiff_id.pow 2)),?_⟩
  obtain ⟨A,hA,ha⟩ := H.compact.isCompact.isBounded.exists_pos_norm_le
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-A-1) (b:=A+1))
  intro x hx
  have hn : χ (x^2) ≠ 0 := by
    intro he
    exact hx (by simp [squaredBand,he])
  have ht := ha _ (subset_tsupport _ hn)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at ht
  exact ⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩

theorem chirp_test (hf : Test f) (a : ℝ) : Test (chirp a f) := by
  refine ⟨?_,hf.compact.mul_left⟩
  exact (((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_id.pow 2))).mul contDiff_const).cexp).mul hf.smooth

theorem slope_test (hf : Test f) : Test (slope f) :=
  ⟨((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).mul hf.smooth,
    hf.compact.mul_left⟩

theorem chirp_deriv (hf : Test f) (a : ℝ) :
    deriv (chirp a f) = fun x => chirp a (deriv f) x + (a:ℂ)*chirp a (slope f) x := by
  funext x
  have he := ((((hasDerivAt_id' x).pow 2).const_mul a).ofReal_comp.mul_const
    Complex.I).cexp
  have hx := he.mul (hf.smooth.differentiable (by simp) x).hasDerivAt
  rw [show deriv (chirp a f) x = _ from hx.deriv]
  unfold chirp slope
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem fourier_sum (hf : Test f) (hg : Test g) (a : ℂ) (r : ℝ) :
    𝓕 (fun x => f x + a*g x) r = 𝓕 f r + a*𝓕 g r := by
  rw [Real.fourier_eq',Real.fourier_eq',Real.fourier_eq']
  simp only [smul_eq_mul]
  rw [← integral_const_mul,← integral_add]
  · apply integral_congr_ae
    filter_upwards with x
    ring
  · apply Continuous.integrable_of_hasCompactSupport _ hf.compact.mul_left
    have hf' := hf.smooth.continuous
    fun_prop
  · apply Integrable.const_mul
    apply Continuous.integrable_of_hasCompactSupport _ hg.compact.mul_left
    have hg' := hg.smooth.continuous
    fun_prop

theorem chirp_moment (n : ℕ) (hf : Test f) :
    ∃ C : ℝ, 0 < C ∧ ∀ a r : ℝ, |r|^n * ‖𝓕 (chirp a f) r‖ ≤ C*(1+|a|)^n := by
  induction n generalizing f with
  | zero =>
    have hpos : 0 ≤ size f := integral_nonneg (fun _ => norm_nonneg _)
    refine ⟨1+size f,by positivity,fun a r => ?_⟩
    simp only [pow_zero,one_mul,mul_one]
    refine (fourier_size _ _).trans ?_
    have he : size (chirp a f) = size f := by
      simp only [size,chirp,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    rw [he]
    linarith
  | succ n ih =>
    obtain ⟨C,hC,hc⟩ := ih hf.d
    obtain ⟨D,hD,hd⟩ := ih (slope_test hf)
    refine ⟨C+D,by positivity,fun a r => ?_⟩
    rw [pow_succ,mul_assoc]
    refine (mul_le_mul_of_nonneg_left ((chirp_test hf a).deriv_frequency r)
      (by positivity)).trans ?_
    rw [chirp_deriv hf,fourier_sum (chirp_test hf.d a) (chirp_test (slope_test hf) a)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_add,mul_left_comm (|r|^n) |a|]
    refine (add_le_add (hc a r) (mul_le_mul_of_nonneg_left (hd a r) (abs_nonneg a))).trans ?_
    rw [pow_succ]
    nlinarith [mul_nonneg (mul_nonneg hC.le (pow_nonneg
      (show 0 ≤ 1+|a| by positivity) n)) (abs_nonneg a),
      mul_nonneg hD.le (pow_nonneg (show 0 ≤ 1+|a| by positivity) n)]

theorem chirp_weight (H : Profile χ) {T : ℝ} (ht : 0 ≤ T) :
    ∃ D : ℝ, 0 < D ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ t, |t| ≤ T → ∀ s : ℝ,
      (1+s^2)^2 * ‖𝓕 (chirp (-t/h) (squaredBand χ)) s‖ ≤ D/h^4 := by
  obtain ⟨C,hC,hc⟩ := chirp_moment 0 (squared_test H)
  obtain ⟨A,hA,ha⟩ := chirp_moment 4 (squared_test H)
  refine ⟨2*(C+A)*(1+T)^4,by positivity,?_⟩
  rintro h ⟨hh,h₁⟩ t htime s
  let a := -t/h
  let U := ‖𝓕 (chirp a (squaredBand χ)) s‖
  have ha' : 1+|a| ≤ (1+T)/h := by
    unfold a
    rw [abs_div,abs_neg,abs_of_pos hh,le_div_iff₀ hh,add_mul,one_mul,div_mul_cancel₀ _ hh.ne']
    exact add_le_add h₁ htime
  have hhigh : s^4 * U ≤ A*((1+T)/h)^4 := by
    have hv := ha a s
    rw [show |s|^4 = s^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha' 4) hA.le)
  have hlow : U ≤ C*((1+T)/h)^4 := by
    refine (show U ≤ C by simpa [U] using hc a s).trans ?_
    exact le_mul_of_one_le_right hC.le (one_le_pow₀ (by linarith [abs_nonneg a]))
  calc
    _ ≤ 2*(1+s^4)*U := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (s^2-1)]) (norm_nonneg _)
    _ ≤ 2*(C+A)*((1+T)/h)^4 := by linarith
    _ = _ := by rw [div_pow]; ring

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
end
