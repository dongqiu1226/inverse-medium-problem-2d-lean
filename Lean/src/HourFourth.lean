import HourC11Prior

noncomputable section
namespace Helmholtz.Nontrapping.PhysicalPrior
open MeasureTheory Filter FourierTransform ShellGain LongChain
open Helmholtz.Data (Medium energyError)
open Helmholtz.P1S5Kernel (direction factor phase_limit fatou_l2)
open scoped Topology

theorem twice_action {u v : Medium} {g : Signal} {j : Fin 2} {t : ℝ}
    (he : (g : Plane → ℂ) =ᵐ[volume] twice (mediumDifference u v) j t) :
    ∀ᵐ ξ ∂(volume : Measure Plane), ang g ξ =
      (slope (Helmholtz.P1S5Kernel.phase j (turn⁻¹ • ξ)) 0 t)^2 * mediumProfile u v (chart ξ) := by
  have hi := difference_integrable u v
  have hi₁ : Integrable (increment 1 j t (mediumDifference u v)) :=
    ((hi.comp_add_right (t • direction j)).sub hi).smul (1*t⁻¹)
  have hi₂ : Integrable (g : Plane → ℂ) :=
    (((hi₁.comp_add_right (t • direction j)).sub hi₁).smul (1*t⁻¹)).congr he.symm
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Plane) (inv_ne_zero turn_pos.ne')
  filter_upwards [hq.ae_eq (fourier_ae g hi₂)] with ξ hx
  change FT g (turn⁻¹ • ξ) = 𝓕 (g : Plane → ℂ) (turn⁻¹ • ξ) at hx
  rw [ang,hx,Real.fourier_congr_ae he,twice,increment_fourier hi₁,increment_fourier hi,
    one_smul,one_smul,mediumProfile,chart.symm_apply_apply]
  simp only [Complex.real_smul]
  ring

def directional (u v : Medium) (j : Fin 2) (ξ : Plane) :=
  (ξ j)^4 * ‖mediumProfile u v (chart ξ)‖^2

theorem fourth {u v : Medium} {M : ℝ} (hm : 0 ≤ M)
    (hu : C11 M u) (hv : C11 M v) (j : Fin 2) :
    Integrable (directional u v j) ∧ (∫ ξ, directional u v j ξ) ≤ ballCost M ^ 2 := by
  let t := fun n : ℕ => 1/((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht' (n : ℕ) : t n ≤ 1 := div_le_self zero_le_one (by simp)
  have hl : Tendsto t atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (ht n).ne'⟩
  choose g hb he using fun n => twice_signal hm hu hv j (ht n) (ht' n)
  choose G hG hG' using fun n => angular_signal (g n)
  let f := fun ξ => (factor j (turn⁻¹ • ξ))^2 * mediumProfile u v (chart ξ)
  have hc : Continuous (fun ξ : Plane => factor j (turn⁻¹ • ξ)) := by unfold factor; fun_prop
  have hcont : Continuous f := (hc.pow 2).mul ((profile_continuous u v).comp chart.continuous)
  have htend : ∀ᵐ ξ ∂(volume : Measure Plane), Tendsto (fun n => G n ξ) atTop (𝓝 (f ξ)) := by
    filter_upwards [ae_all_iff.mpr hG,ae_all_iff.mpr (fun n => twice_action (he n))] with ξ hξ hξ'
    refine ((((phase_limit j (turn⁻¹ • ξ)).comp hl).pow 2).mul_const
      (mediumProfile u v (chart ξ))).congr ?_
    intro n
    exact ((hξ n).trans (hξ' n)).symm
  have hs := fatou_l2 (g := G) hcont.measurable (fun n => (hG' n).trans_le (hb n)) htend
  have heq : (fun ξ => ‖f ξ‖^2) = directional u v j := by
    funext ξ
    have hfac : 2*Real.pi*(turn⁻¹ • ξ) j = ξ j := by
      change turn * (turn⁻¹ * ξ j) = _
      exact mul_inv_cancel_left₀ turn_pos.ne' _
    unfold directional f factor
    rw [norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,hfac,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,mul_pow]
    ring
  rw [heq] at hs
  exact hs

theorem weight_four (ξ : Plane) :
    weight (chart ξ) ^ (2*(2:ℝ)) ≤ 3 * (1 + (ξ 0)^4 + (ξ 1)^4) := by
  have hs : (ξ 0)^2 + (ξ 1)^2 = ‖ξ‖^2 := by
    simpa only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,pow_two] using
      real_inner_self_eq_norm_sq ξ
  rw [weight,chart.norm_map,show 2*(2:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),← hs]
  norm_num only [show (2:ℕ)*2=4 by decide]
  nlinarith only [sq_nonneg (1-(ξ 0)^2),sq_nonneg (1-(ξ 1)^2),
    sq_nonneg ((ξ 0)^2-(ξ 1)^2)]

theorem prior_c11 {u v : Medium} {M : ℝ} (hm : 0 ≤ M)
    (hu : C11 M u) (hv : C11 M v) :
    Integrable (priorDensity 2 (mediumProfile u v)) ∧
      (∫ x, priorDensity 2 (mediumProfile u v) x) ≤ (3*ballCost M)^2 := by
  let f := mediumProfile u v
  obtain ⟨h₀,e₀⟩ := fourth hm hu hv 0
  obtain ⟨h₁,e₁⟩ := fourth hm hu hv 1
  obtain ⟨hi,he⟩ := medium_plancherel u v
  have hi' : Integrable (density f ∘ chart) := (MeasureTheory.integrable_comp chart _).mpr hi
  let G := fun ξ : Plane => 3 * (density f (chart ξ) + directional u v 0 ξ + directional u v 1 ξ)
  have hG : Integrable G := ((hi'.add h₀).add h₁).const_mul 3
  have hle (ξ : Plane) : priorDensity 2 f (chart ξ) ≤ G ξ := by
    refine (mul_le_mul_of_nonneg_right (weight_four ξ) (sq_nonneg ‖f (chart ξ)‖)).trans_eq ?_
    unfold G density directional f
    ring
  have hc : Continuous (priorDensity 2 f) := by
    have hf : Continuous f := profile_continuous u v
    unfold priorDensity weight density
    fun_prop (disch := positivity)
  have hpr : Integrable (priorDensity 2 f ∘ chart) := by
    refine hG.mono_nonneg (hc.comp chart.continuous).aestronglyMeasurable
      (Eventually.of_forall ?_) (Eventually.of_forall hle)
    intro ξ
    simp only [Function.comp_apply,priorDensity,weight,density]
    positivity
  refine ⟨(MeasureTheory.integrable_comp chart _).mp hpr,?_⟩
  rw [← MeasureTheory.integral_comp chart]
  refine (integral_mono hpr hG hle).trans ?_
  unfold G
  rw [integral_const_mul,integral_add (show Integrable (fun ξ => density f (chart ξ) + directional u v 0 ξ) volume from hi'.add h₀) h₁,integral_add (show Integrable (fun ξ => density f (chart ξ)) volume from hi') h₀,
    MeasureTheory.integral_comp chart]
  change 3 * ((∫ ξ, density (mediumProfile u v) ξ) + _ + _) ≤ _
  rw [← he]
  nlinarith only [pair_energy hm hu hv,e₀,e₁]

end Helmholtz.Nontrapping.PhysicalPrior
end
