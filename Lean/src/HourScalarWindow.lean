import HourGramPhysical
import ScOffGap

/- Lemma 4.3, complementary energies. Work in the continuous calculus
of the same bounded resolvent as in Lemma 4.4. Compact positive
spectral support removes the singularity at Re z = 0. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory FourierTransform
open scoped Real Topology ContDiff SchwartzMap
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Calculus (time energy vanishes)

def oscillate («ω» : ℝ → ℝ) (h E t : ℝ) :=
  Complex.exp (((t*E/h:ℝ):ℂ)*Complex.I) * («ω» t:ℂ)

def packet (χ «ω» : ℝ → ℝ) (h E t : ℝ) (z : ℂ) :=
  oscillate «ω» h E t * time χ h t z

def centre (h E r : ℝ) := (r-E)/(2*π*h)

variable {χ «ω» : ℝ → ℝ} {h E δ Λ : ℝ}

theorem packet_cont (H : Profile χ) (hw : Continuous «ω») (h E : ℝ) :
    Continuous (Function.uncurry (packet χ «ω» h E)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hz : x.2.re = 0
  · have he : Function.uncurry (packet χ «ω» h E) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(continuous_snd.tendsto x).eventually (vanishes H.compact H.positive hz)]
        with p hp
      change packet χ «ω» h E p.1 p.2 = 0
      simp [packet,time,hp]
    exact continuousAt_const.congr he.symm
  have hc : ContinuousAt (fun p : ℝ × ℂ => energy p.2) x :=
    ((Complex.continuous_re.comp continuous_snd).continuousAt.inv₀ hz).sub continuousAt_const
  have hχ := H.smooth.continuous
  unfold Function.uncurry packet oscillate time
  fun_prop

theorem packet_transform (hh : 0 < h) (χ : ℝ → ℝ) (E : ℝ) (z : ℂ) :
    (∫ t, packet χ «ω» h E t z) =
      𝓕 (fun t => («ω» t:ℂ)) (centre h E (energy z)) * (χ (energy z):ℂ) := by
  rw [Real.fourier_eq',← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  simp only [packet,oscillate,time,Real.inner_apply,smul_eq_mul]
  rw [show ∀ a b c d : ℂ, a*b*(c*d) = a*c*b*d by intros; ring,← Complex.exp_add]
  congr 3
  unfold centre
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp <;> ring

theorem weight (hh : 0 < h) (hd : 0 < δ) (hl : 0 ≤ Λ)
    {r : ℝ} (hr : |r| ≤ Λ) (hg : δ ≤ |r-E|) :
    1+|E| ≤ (2*π/gapFactor δ Λ)*h*‖centre h E r‖ := by
  have hp := gap_factor_positive hd hl
  have he := relative_gap hd hl hr hg
  rw [centre,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 2*π*h),
    show 2*π/gapFactor δ Λ*h*(|r-E|/(2*π*h)) = |r-E|/gapFactor δ Λ by field_simp]
  exact (le_div_iff₀ hp).mpr (by rwa [mul_comm])

def Gap (χ : ℝ → ℝ) (J : Set ℝ) (δ : ℝ) :=
  ∀ E ∉ J, ∀ r : ℝ, χ r ≠ 0 → δ ≤ |r-E|

theorem margin {J : Set ℝ} (H : Profile χ) (hj : IsOpen J)
    (hs : tsupport χ ⊆ J) : ∃ δ : ℝ, 0 < δ ∧ Gap χ J δ := by
  obtain ⟨δ,hδ,h⟩ := H.compact.isCompact.exists_cthickening_subset_open hj hs
  refine ⟨δ,hδ,fun E hE r hr => ?_⟩
  by_contra! hd
  apply hE
  exact h (Metric.mem_cthickening_of_dist_le E r δ _ (subset_tsupport χ hr)
    (by rw [Real.dist_eq,abs_sub_comm];exact hd.le))

theorem scalar_decay {J : Set ℝ} (H : Profile χ) (hd : 0 < δ) (hg : Gap χ J δ)
    (hw : ContDiff ℝ ∞ «ω») (hk : HasCompactSupport «ω») (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, 0 < h → ∀ E ∉ J, ∀ z : ℂ,
      ‖∫ t, packet χ «ω» h E t z‖ * (1+|E|)^n ≤ D*h^n := by
  obtain ⟨R,hR⟩ := H.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨C,hC⟩ := H.compact.exists_bound_of_continuousOn H.smooth.continuous.continuousOn
  let w : 𝓢(ℝ,ℂ) := (hk.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hw)
  obtain ⟨D,hD,hf⟩ := (𝓕 w).decay n 0
  let L := 2*π / gapFactor δ |R|
  have hL : 0 < L := div_pos (by positivity) (gap_factor_positive hd (abs_nonneg _))
  refine ⟨D*|C| * L^n,by positivity,?_⟩
  intro h hh E hE z
  rw [packet_transform hh]
  by_cases hz : χ (energy z) = 0
  · rw [hz,Complex.ofReal_zero,mul_zero,norm_zero,zero_mul]
    positivity
  let ξ := centre h E (energy z)
  have hx : 1+|E| ≤ L*h*‖ξ‖ :=
    weight hh hd (abs_nonneg R)
      ((show |energy z| ≤ R from hR _ (subset_tsupport χ hz)).trans (le_abs_self R))
      (hg E hE _ hz)
  have hf' := hf ξ
  rw [norm_iteratedFDeriv_zero,SchwartzMap.fourier_coe] at hf'
  have hb : ‖(χ (energy z):ℂ)‖ ≤ |C| := by
    rw [Complex.norm_real]
    exact (hC _ (subset_tsupport χ hz)).trans (le_abs_self _)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx n) (by positivity)).trans ?_
  change ‖𝓕 (⇑w) ξ‖ * ‖(χ (energy z):ℂ)‖ * (L*h*‖ξ‖)^n ≤ _
  calc
    _ = (‖ξ‖^n * ‖𝓕 (⇑w) ξ‖) * ‖(χ (energy z):ℂ)‖ * L^n * h^n := by
      simp only [mul_pow]; ring
    _ ≤ _ := by gcongr

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
