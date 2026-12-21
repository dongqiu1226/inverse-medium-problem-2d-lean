import HourATest
import Helmholtz.P1S5Derivative

/-! The scaled derivative estimate needed after contracting the two
angular variables. Difference quotients avoid a differentiability
assumption on the integral kernel of a Hilbert–Schmidt test. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Filter FourierTransform LongChain
open Helmholtz.P1S5Kernel (direction factor fatou_l2 shift_fourier phase_limit)
open scoped ComplexConjugate Topology

def increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (j : Fin 2) (t : ℝ) (u : Plane → E) (x : Plane) : E :=
  (h*t⁻¹) • (u (x+t • direction j) - u x)

def ScaledL2 (u : Signal) (h M : ℝ) : Prop :=
  Integrable (u : Plane → ℂ) ∧ ‖u‖ ≤ M ∧
    ∀ j : Fin 2, ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ g : Signal,
      ‖g‖ ≤ M ∧ (g : Plane → ℂ) =ᵐ[volume] increment h j t (u : Plane → ℂ)

theorem increment_fourier {u : Plane → ℂ} (hi : Integrable u)
    (h : ℝ) (j : Fin 2) (t : ℝ) (ξ : Plane) :
    𝓕 (increment h j t u) ξ =
      h • (slope (Helmholtz.P1S5Kernel.phase j ξ) 0 t * 𝓕 u ξ) := by
  have hs := hi.comp_add_right (t • direction j)
  have h₁ := (Real.fourierIntegral_convergent_iff ξ).mpr hs
  have h₂ := (Real.fourierIntegral_convergent_iff ξ).mpr hi
  rw [Real.fourier_eq]
  simp only [increment,smul_comm _ (h*t⁻¹)]
  rw [integral_smul]
  simp only [smul_sub]
  rw [integral_sub h₁ h₂]
  change (h*t⁻¹) • (𝓕 (fun x => u (x+t • direction j)) ξ - 𝓕 u ξ) = _
  rw [shift_fourier,slope_def_module,sub_zero,
    show Helmholtz.P1S5Kernel.phase j ξ 0 = 1 by simp [Helmholtz.P1S5Kernel.phase],
    smul_mul_assoc,sub_mul,one_mul,smul_smul]

theorem ang_measurable (u : Signal) : Measurable (ang u) :=
  (show Measurable (fun _ : Plane => turn⁻¹) from measurable_const).smul
    ((Lp.stronglyMeasurable (FT u)).measurable.comp
      ((show Measurable (fun _ : Plane => turn⁻¹) from measurable_const).smul measurable_id))

theorem increment_action {u g : Signal} {h t : ℝ} {j : Fin 2}
    (hi : Integrable (u : Plane → ℂ))
    (he : (g : Plane → ℂ) =ᵐ[volume] increment h j t (u : Plane → ℂ)) :
    ∀ᵐ ξ ∂(volume : Measure Plane),
      ang g ξ = h • (slope (Helmholtz.P1S5Kernel.phase j (turn⁻¹ • ξ)) 0 t * ang u ξ) := by
  have hgi : Integrable (g : Plane → ℂ) := by
    apply Integrable.congr _ he.symm
    simpa only [increment, Complex.real_smul, Pi.sub_def] using!
      ((hi.comp_add_right (t • direction j)).sub hi).const_mul ((h*t⁻¹:ℝ):ℂ)
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Plane)
    (inv_ne_zero turn_pos.ne')
  filter_upwards [hq.ae_eq (fourier_ae u hi), hq.ae_eq (fourier_ae g hgi)] with ξ hx hy
  change FT u (turn⁻¹ • ξ) = 𝓕 (u : Plane → ℂ) (turn⁻¹ • ξ) at hx
  change FT g (turn⁻¹ • ξ) = 𝓕 (g : Plane → ℂ) (turn⁻¹ • ξ) at hy
  rw [ang,ang,hx,hy,Real.fourier_congr_ae he,increment_fourier hi]
  simp only [Complex.real_smul]
  ring

theorem directional_energy {u : Signal} {h M : ℝ}
    (hu : ScaledL2 u h M) (j : Fin 2) :
    Integrable (fun ξ : Plane => (h*ξ j)^2 * ‖ang u ξ‖^2) ∧
      (∫ ξ : Plane, (h*ξ j)^2 * ‖ang u ξ‖^2) ≤ M^2 := by
  let t := fun n : ℕ => 1/((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht' (n : ℕ) : t n ≤ 1 := div_le_self zero_le_one (by simp)
  have hl : Tendsto t atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (ht n).ne'⟩
  choose g hb he using fun n => hu.2.2 j (t n) (ht n) (ht' n)
  choose G hG hG' using fun n => angular_signal (g n)
  let f := fun ξ => h • (factor j (turn⁻¹ • ξ) * ang u ξ)
  have hm : Measurable f := by
    have hc : Continuous (fun ξ : Plane => factor j (turn⁻¹ • ξ)) := by unfold factor; fun_prop
    exact (show Measurable (fun _ : Plane => h) from measurable_const).smul (hc.measurable.mul (ang_measurable u))
  have htend : ∀ᵐ ξ ∂(volume : Measure Plane), Tendsto (fun n => G n ξ) atTop (𝓝 (f ξ)) := by
    filter_upwards [ae_all_iff.mpr hG,ae_all_iff.mpr
      (fun n => increment_action hu.1 (he n))] with ξ hξ hξ'
    refine ((tendsto_const_nhds (x := h)).smul
      (((phase_limit j (turn⁻¹ • ξ)).comp hl).mul_const (ang u ξ))).congr ?_
    intro n
    exact ((hξ n).trans (hξ' n)).symm
  have hs := fatou_l2 (g := G) hm (fun n => (hG' n).trans_le (hb n)) htend
  have heq (ξ : Plane) : ‖f ξ‖^2 = (h*ξ j)^2 * ‖ang u ξ‖^2 := by
    have hfac : 2*Real.pi*(turn⁻¹ • ξ) j = ξ j := by
      change turn * (turn⁻¹ * ξ j) = _
      exact mul_inv_cancel_left₀ turn_pos.ne' _
    unfold f factor
    rw [norm_smul,norm_mul,norm_mul,Complex.norm_I,mul_one,hfac,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,mul_pow,mul_assoc]
  simpa only [heq] using hs

/-- A bound at both coordinate directions suffices for the radial
weight, including the cutoff in the dual test. -/
theorem scaled_energy {u : Signal} {h M : ℝ} {β : Plane → ℂ}
    (hu : ScaledL2 u h M) (hc : Continuous β) (hb : ∀ ξ, ‖1-β ξ‖ ≤ 1) :
    Integrable (fun ξ => ((1+h*‖ξ‖)*‖1-β (h • ξ)‖*‖ang u ξ‖)^2) ∧
      (∫ ξ, ((1+h*‖ξ‖)*‖1-β (h • ξ)‖*‖ang u ξ‖)^2) ≤ (3*M)^2 := by
  obtain ⟨g,hg,hg'⟩ := angular_signal u
  have hi : Integrable (fun ξ => ‖ang u ξ‖^2) :=
    ((Lp.memLp g).norm.integrable_sq).congr (by
      filter_upwards [hg] with ξ hξ
      rw [hξ])
  have hu' : (∫ ξ, ‖ang u ξ‖^2) ≤ M^2 := by
    apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) hu.2.1 2)
    rw [← hg',signal_energy]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hg] with ξ hξ
    rw [hξ]
  obtain ⟨hi₀,he₀⟩ := directional_energy hu 0
  obtain ⟨hi₁,he₁⟩ := directional_energy hu 1
  let R := fun ξ : Plane => ((1+h*‖ξ‖)*‖1-β (h • ξ)‖*‖ang u ξ‖)^2
  let T := fun ξ : Plane => 2*(‖ang u ξ‖^2 +
    (h*ξ 0)^2*‖ang u ξ‖^2 + (h*ξ 1)^2*‖ang u ξ‖^2)
  have ht : Integrable T := ((hi.add hi₀).add hi₁).const_mul 2
  have hp (ξ : Plane) : R ξ ≤ T ξ := by
    have hs : (ξ 0)^2 + (ξ 1)^2 = ‖ξ‖^2 := by
      simpa only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,pow_two] using
        real_inner_self_eq_norm_sq ξ
    have he : ((1+h*‖ξ‖)*‖1-β (h • ξ)‖)^2 ≤ 2*(1+(h*‖ξ‖)^2) := by
      rw [mul_pow]
      refine (mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (hb _))).trans ?_
      nlinarith [sq_nonneg (1-h*‖ξ‖)]
    unfold R T
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_
    rw [mul_pow h ‖ξ‖,← hs]
    ring
  have hr : Integrable R := by
    have hc' : Continuous (fun ξ : Plane => (1+h*‖ξ‖)*‖1-β (h • ξ)‖) := by fun_prop
    refine ht.mono_nonneg
      ((hc'.measurable.mul (ang_measurable u).norm).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hp)
  refine ⟨hr,(integral_mono hr ht hp).trans ?_⟩
  unfold T
  have ha := integral_add (hi.add hi₀) hi₁
  simp only [Pi.add_apply] at ha
  rw [integral_const_mul, ha, integral_add hi hi₀]
  nlinarith only [hu',he₀,he₁,sq_nonneg M]

end Helmholtz.Nontrapping.ShellGain
end
