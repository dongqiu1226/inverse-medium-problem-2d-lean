import ScTimePair
import TimeRepresentative

/-!
The bilinear Plancherel identity needed by the Gram computation follows
from the one-dimensional L² transform. Reflect and conjugate the second
function, then scale cyclic frequency by -2πh. This convention gives
g(-t) and a positive Jacobian 2πh.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter FourierTransform
open scoped Topology Real ComplexConjugate
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (BilinearPlancherel timeTransform)
open Helmholtz.WaveWindow.FirstWave.TimeRepresentative (lp_agreement)

variable {f g : ℝ → ℂ}

theorem time_rep (hf : Integrable f) (hm : MemLp f 2 volume) :
    (fun ξ => (𝓕 (hm.toLp f)) ξ) =ᵐ[volume] 𝓕 f := by
  have he := hm.coeFn_toLp
  exact (lp_agreement _ (hf.congr he.symm)).trans
    (ae_of_all _ fun x => Real.fourier_congr_ae he x)

theorem time_pair (hf : Integrable f) (hm : MemLp f 2 volume)
    (hg : Integrable g) (hn : MemLp g 2 volume) :
    Integrable (fun ξ => 𝓕 f ξ * conj (𝓕 g ξ)) ∧
      (∫ ξ, 𝓕 f ξ * conj (𝓕 g ξ)) = ∫ x, f x * conj (g x) := by
  let u := hm.toLp f
  let v := hn.toLp g
  have he : (fun ξ => inner ℂ ((𝓕 v) ξ) ((𝓕 u) ξ)) =ᵐ[volume]
      (fun ξ => 𝓕 f ξ * conj (𝓕 g ξ)) := by
    filter_upwards [time_rep hf hm,time_rep hg hn] with ξ hx hy
    simp [u,v,hx,hy]
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (𝓕 v) (𝓕 u)).congr he,?_⟩
  rw [← integral_congr_ae he,← L2.inner_def,Lp.inner_fourier_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp,hn.coeFn_toLp] with x hx hy
  simp [u,v,hx,hy]

def reflected (g : ℝ → ℂ) (t : ℝ) := conj (g (-t))

theorem time_reflection (g : ℝ → ℂ) (ξ : ℝ) :
    conj (𝓕 (reflected g) ξ) = 𝓕 g ξ := by
  rw [Real.fourier_eq',Real.fourier_eq',← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  filter_upwards with t
  simp only [reflected,smul_eq_mul,map_mul,starRingEnd_self_apply,← Complex.exp_conj,
    Real.inner_apply]
  congr 2
  simp [Complex.conj_I,map_ofNat]
  <;> ring

theorem time_rescale (f : ℝ → ℂ) {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    timeTransform h f (-(2*π*h)*ξ) = 𝓕 f ξ := by
  rw [timeTransform,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul,Real.inner_apply]
  congr 2
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
  <;> ring

theorem bilinear : BilinearPlancherel := by
  intro f g hf hk hg hs h hh
  have hr : Continuous (reflected g) := (hg.comp continuous_neg).star
  have hkr : HasCompactSupport (reflected g) := by
    apply HasCompactSupport.intro (hs.isCompact.image continuous_neg)
    intro t ht
    have hn : -t ∉ tsupport g := fun h => ht ⟨-t,h,neg_neg t⟩
    simp [reflected,image_eq_zero_of_notMem_tsupport hn]
  obtain ⟨hi,he⟩ := time_pair (hf.integrable_of_hasCompactSupport hk)
    (hf.memLp_of_hasCompactSupport hk) (hr.integrable_of_hasCompactSupport hkr)
    (hr.memLp_of_hasCompactSupport hkr)
  let F := fun E => timeTransform h f E * timeTransform h g E
  have hscale : (fun ξ : ℝ => F (-(2*π*h)*ξ)) =
      (fun ξ => 𝓕 f ξ * conj (𝓕 (reflected g) ξ)) := by
    funext ξ
    rw [time_reflection]
    simp only [F,time_rescale _ hh]
  have hp : 0 < 2*π*h := by positivity
  constructor
  · apply (integrable_comp_smul_iff volume F (neg_ne_zero.mpr hp.ne')).mp
    simpa only [smul_eq_mul,hscale] using (show Integrable (fun ξ : ℝ => F (-(2*π*h)*ξ))
      from hscale.symm ▸ hi)
  change (∫ E, F E) = _
  have hj : (∫ ξ : ℝ, F (-(2*π*h)*ξ)) = ∫ t, f t*g (-t) := by
    rw [hscale,he]
    simp [reflected]
  rw [← hj,Measure.integral_comp_mul_left F (-(2*π*h)),abs_inv,abs_neg,abs_of_pos hp,
    Complex.real_smul,Complex.ofReal_inv,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

end Helmholtz.Nontrapping.ShellGain.Early
end
