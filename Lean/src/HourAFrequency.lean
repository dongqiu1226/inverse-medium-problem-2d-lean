import HourASize

/-!
Elementary frequency localization. A low projection at radius b
is used inside a second one at radius B ≥ 4b. The functions are
not assumed to be compact after projecting.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Filter FourierTransform
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (scaled posPhase)
open Helmholtz.HourD (direct_cyclic)
open scoped Real ComplexConjugate SchwartzMap ContDiff

variable {f g : Function2} {A b B C h : ℝ} {K J : 𝓢(Plane,ℂ)}

def high (K : 𝓢(Plane,ℂ)) (h : ℝ) (f : Function2) := f - average K h f

def symbol (K : 𝓢(Plane,ℂ)) (h : ℝ) (ξ : Plane) := 1 - 𝓕 K (h • ξ)

def moment (K : 𝓢(Plane,ℂ)) (p : ℕ) := ∫ z, ‖z‖^p*‖K z‖

theorem moment_nn (K : 𝓢(Plane,ℂ)) (p : ℕ) : 0 ≤ moment K p :=
  integral_nonneg (fun z => by positivity)

theorem Regular.low (hf : Regular f) (K : 𝓢(Plane,ℂ)) (h : ℝ) : Regular (average K h f) := by
  obtain ⟨hc,hi,D,hb⟩ := hf
  exact ⟨average_continuous K h hc hb,average_integrable K h hc hi,_,average_bound K h hb⟩

theorem Regular.high_mem (hf : Regular f) (K : 𝓢(Plane,ℂ)) (h : ℝ) :
    Regular (high K h f) := hf.sub (hf.low K h)

theorem fft_sub (hf : Integrable f) (hg : Integrable g) (ξ : Plane) :
    𝓕 (f-g) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  rw [← direct_cyclic,← direct_cyclic,← direct_cyclic,direct,direct,direct,Pi.sub_def]
  simp_rw [mul_sub]
  exact integral_sub (direct_integrable hf _) (direct_integrable hg _)

theorem high_fft (hf : Regular f) (K : 𝓢(Plane,ℂ)) (h : ℝ) (ξ : Plane) :
    𝓕 (high K h f) ξ = symbol K h ξ * 𝓕 f ξ := by
  rw [high,fft_sub hf.2.1 (hf.low K h).2.1,average_fourier K h hf.1 hf.2.1,
    symbol,sub_mul,one_mul]

theorem symbol_zero (hk : FrequencyCut K B) {ξ : Plane} (hξ : ‖scaled h ξ‖ ≤ B) :
    symbol K h ξ = 0 := by
  rw [symbol,hk.1 _ (by rw [scaled_comp]; exact hξ),sub_self]

theorem symbol_one (hk : FrequencyCut K B) {ξ : Plane} (hξ : 2*B < ‖scaled h ξ‖) :
    symbol K h ξ = 1 := by
  rw [symbol,hk.2.1 _ (by rw [scaled_comp]; exact hξ),sub_zero]

theorem Size.high_bound (hf : Size f A) (hr : Regular f) (hk : FrequencyCut K B)
    (h : ℝ) : Size (high K h f) A := by
  have hR := hr.high_mem K h
  apply Size.back _ hR
  refine (hf.fft hr.2.1).mono hR.fourier ?_
  intro ξ
  rw [high_fft hr,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hk.2.2 _)

theorem band_column (hf : Regular f) (hk : FrequencyCut K B) (h : ℝ) :
    LowColumn (average K h f) h B := by
  have hr := hf.low K h
  refine ⟨hr.1,hr.2.1,?_⟩
  intro ξ hξ
  rw [average_fourier K h hf.1 hf.2.1,hk.2.1 _ (by rw [scaled_comp]; exact hξ),zero_mul]

theorem cut_product (hf : Regular f) (hg : Regular g) (hj : FrequencyCut J b)
    (hh : 0 < h) {ξ : Plane} (hξ : 4*b < ‖scaled h ξ‖) :
    𝓕 (average J h f * average J h g) ξ = 0 := by
  have h' : h • (turn • ξ) = scaled h ξ := by rw [smul_comm,scaled,smul_smul]; rfl
  have he := lowColumn_product hh (band_column hf hj h) (band_column hg hj h)
    (turn • ξ) (by rwa [h'])
  rw [← direct_cyclic,direct]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with x
  rw [Pi.mul_apply,posPhase,phase,real_inner_smul_right,← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  unfold turn
  push_cast
  ring_nf

theorem band_error {n : Plane → ℝ} (hf : Regular f) (hn : Regular (profile n))
    (hk : FrequencyCut K B) (hj : FrequencyCut J b) (hh : 0 < h) (hb : 4*b ≤ B)
    (hc : Continuous n) (hm : ∀ x, |n x| ≤ C)
    (hr : Size (high J h (profile n) * average J h f) A) :
    Size (high K h ((fun x => (n x:ℂ)) * average J h f)) A := by
  let g := average J h f
  let p := average J h (profile n)
  let v := (fun x => (n x:ℂ))*g
  let e := high J h (profile n)*g
  have hg : Regular g := hf.low J h
  have hp : Regular p := hn.low J h
  have hv : Regular v := hg.product (Complex.continuous_ofReal.comp hc)
    (fun x => by simpa [Real.norm_eq_abs] using hm x)
  have hpg : Regular (p*g) := hg.product hp.1 hp.2.2.choose_spec
  have he : e = v - g - p*g := by
    funext x
    simp only [e,v,g,p,high,profile,Pi.mul_apply,Pi.sub_apply,Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  have hre : Regular e := he.symm ▸ (hv.sub hg).sub hpg
  apply Size.back _ (hv.high_mem K h)
  refine ((hr.high_bound hre hk h).fft (hre.high_mem K h).2.1).mono
    (hv.high_mem K h).fourier ?_
  intro ξ
  change ‖𝓕 (high K h v) ξ‖ ≤ ‖𝓕 (high K h e) ξ‖
  rw [high_fft hv,high_fft hre]
  by_cases hξ : ‖scaled h ξ‖ ≤ B
  · rw [symbol_zero hk hξ,zero_mul,zero_mul]
  have hl := hb.trans_lt (lt_of_not_ge hξ)
  have hl' : 2*b < ‖scaled h ξ‖ := by
    by_cases hb' : 0 ≤ b
    · linarith
    · linarith [norm_nonneg (scaled h ξ)]
  rw [he,fft_sub (hv.sub hg).2.1 hpg.2.1,fft_sub hv.2.1 hg.2.1,
    (band_column hf hj h).2.2 ξ hl',cut_product hn hf hj hh hl,sub_zero,sub_zero]

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
