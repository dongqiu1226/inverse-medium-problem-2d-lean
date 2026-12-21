import HourEAngles

/-! Shear the two angular variables, with translation on a whole period.
No pushforward density or exceptional set assumption is needed. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data
open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Lines (hat_continuous)
open Helmholtz.P1ChordArea (Pair)
open scoped Real
set_option maxHeartbeats 2300000

theorem angleE_integrable {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f angles :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

theorem pairE_integrable {f : Pair → ℝ} (hf : Continuous f) :
    Integrable f arcPair := by
  change IntegrableOn f (angles ×ˢ angles)
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

theorem arcPairE_prod : arcPair = (volume.restrict angles).prod (volume.restrict angles) := by
  rw [arcPair,Measure.prod_restrict,Measure.volume_eq_prod]

theorem angleE_translate {F : ℝ → ℝ} (hF : Function.Periodic F (2*π)) (y : ℝ) :
    (∫ s in angles, F (s+y)) = ∫ s in angles, F s := by
  have h := hF.intervalIntegral_add_eq (0+y) 0
  rw [show (0:ℝ)+y+2*π = 2*π+y by ring,
    ← intervalIntegral.integral_comp_add_right F y,zero_add,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)] at h
  rw [angles,integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc]
  exact h

theorem arcPairE_shear {k : ℝ} {G : Plane → ℝ} (hg : Continuous G)
    {R : ℝ → ℝ} (hr : Continuous R)
    (h : ∀ s ∈ angles, (∫ y in angles, G (transferE k (s+y,y))) ≤ R s) :
    (∫ x, G (transferE k x) ∂arcPair) ≤ ∫ s in angles, R s := by
  let g := fun z : Pair => G (transferE k z)
  let u := fun z : Pair => g (z.1+z.2,z.2)
  have hc : Continuous g := hg.comp (transferE_cont k)
  have hu : Continuous u := hc.comp ((continuous_fst.add continuous_snd).prodMk continuous_snd)
  have hi := pairE_integrable hc
  have hj := pairE_integrable hu
  have he (y : ℝ) : (∫ s in angles, g (s,y)) = ∫ s in angles, u (s,y) :=
    (angleE_translate (F:=fun s => g (s,y))
      (fun s => congrArg G (transferE_period k y s)) y).symm
  rw [arcPairE_prod] at hi hj ⊢
  change (∫ z, g z ∂(volume.restrict angles).prod (volume.restrict angles)) ≤ _
  rw [integral_prod_symm _ hi]
  simp_rw [he]
  rw [← integral_prod_symm _ hj,integral_prod _ hj]
  refine integral_mono_ae hj.integral_prod_left (angleE_integrable hr) ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet angles from measurableSet_Ico)] with s hs
  exact h s hs

def turnCostE := 4*π*(1/2:ℝ) + (2*π)*(π+4)

theorem meanE_row {N : ℝ} (hn : 1 ≤ N) (s : ℝ) :
    (∫ y in angles, windowE (N*Real.cos (y+s/2))) ≤ turnCostE/N := by
  have he (y : ℝ) : Real.sin (angleE (1/2) (s/2+π/2) y) = Real.cos (y+s/2) := by
    rw [show angleE (1/2) (s/2+π/2) y = (y+s/2)+π/2 by unfold angleE; ring,
      Real.sin_add_pi_div_two]
  have h := windowE_row_general (by norm_num : (0:ℝ)<1/2) hn
    (show |(0:ℝ)| ≤ N/2 by rw [abs_zero]; linarith) (s/2+π/2)
    (by positivity : (0:ℝ) ≤ 2*π)
  simp only [he,sub_zero] at h
  exact h

theorem radialE_row {k c : ℝ} (hk : 1 ≤ 2*k) (hc : |c| ≤ k) :
    (∫ s in angles, windowE (radialE k s-c)) ≤ rowCostE 1/(2*k) := by
  have h := windowE_row zero_lt_one hk (show |c| ≤ 2*k/2 by linarith) 0
  simpa only [angleE,zero_div,div_one,zero_add,mul_one,angles,radialE] using h

theorem windowE_cont : Continuous windowE :=
  continuous_const.div (by fun_prop) (fun _ => by positivity)

theorem oscillatoryE_cont (N : ℝ) : Continuous (transE (oscillatory N)) := by
  have h := hat_continuous bumpE_integrable
  simp_rw [show transE (oscillatory N) = fun ξ =>
    (hat bumpE (ξ-carrierE N)+hat bumpE (ξ-carrierE (-N)))/2 from
    funext (oscillatoryE_hat N)]
  fun_prop

theorem localizedE_cont {N : ℝ} (hn : 0 < N) : Continuous (transE (localized N)) := by
  have h := hat_continuous bumpE_integrable
  rw [show transE (localized N) = fun ξ =>
    ((N^2:ℝ)⁻¹:ℝ) • hat bumpE (N⁻¹ • ξ) from funext (localizedE_hat hn)]
  fun_prop

def energyE (k : ℝ) (f : Plane → ℝ) :=
  ∫ x, ‖transE f (transferE k x)‖^2 ∂arcPair

def oscCostE (H : ℝ) := H^2*turnCostE*rowCostE 1/2
def locCostE (H : ℝ) := H^2*π*rowCostE 1

variable {H k N : ℝ}

theorem oscillatoryE_energy (h : decayE H) (hn : 1 ≤ N) (hk : N ≤ k) :
    energyE k (oscillatory N) ≤ oscCostE H/(k*N) := by
  have hp := zero_lt_one.trans_le hn
  have hk' := hp.trans_le hk
  let F := fun s => windowE (radialE k s-N)
  have hc : Continuous F := windowE_cont.comp (by unfold radialE; fun_prop)
  let R := fun s => (H^2*F s)*(turnCostE/N)
  have hr : Continuous R := (continuous_const.mul hc).mul continuous_const
  have hg : Continuous (fun ξ => ‖transE (oscillatory N) ξ‖^2) :=
    (oscillatoryE_cont N).norm.pow 2
  have hrow (s : ℝ) (hs : s ∈ angles) :
      (∫ y in angles, ‖transE (oscillatory N) (transferE k (s+y,y))‖^2) ≤ R s := by
    have h₁ : IntegrableOn (fun y => ‖transE (oscillatory N) (transferE k (s+y,y))‖^2) angles :=
      angleE_integrable (hg.comp ((transferE_cont k).comp
        ((continuous_const.add continuous_id).prodMk continuous_id)))
    have h₂ : IntegrableOn (fun y => windowE (N*Real.cos (y+s/2))) angles :=
      angleE_integrable (windowE_cont.comp (by fun_prop))
    refine (integral_mono h₁ (h₂.const_mul (H^2*F s))
      (oscillatoryE_pointwise h hk'.le hp hs)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (meanE_row hn s) (mul_nonneg (sq_nonneg _) (windowE_pos _).le)
  refine (arcPairE_shear hg hr hrow).trans ?_
  unfold R
  rw [integral_mul_const,integral_const_mul]
  have ht : 0 ≤ turnCostE := by unfold turnCostE; positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (radialE_row (by linarith : 1 ≤ 2*k) (c:=N) (by rwa [abs_of_pos hp])) (sq_nonneg H))
    (by positivity : 0 ≤ turnCostE/N)).trans_eq ?_
  unfold oscCostE
  field_simp <;> ring

theorem localizedE_energy (h : decayE H) (hn : 1 ≤ N) (hk : N ≤ k) :
    energyE k (localized N) ≤ locCostE H/(k*N^3) := by
  have hp := zero_lt_one.trans_le hn
  have hk' := hp.trans_le hk
  let F := fun s => windowE (radialE (k/N) s)
  have hc : Continuous F := windowE_cont.comp (by unfold radialE; fun_prop)
  let R := fun s => 2*π*((H^2/N^4)*F s)
  have hr : Continuous R := continuous_const.mul (continuous_const.mul hc)
  have hg : Continuous (fun ξ => ‖transE (localized N) ξ‖^2) :=
    (localizedE_cont hp).norm.pow 2
  have hrow (s : ℝ) (hs : s ∈ angles) :
      (∫ y in angles, ‖transE (localized N) (transferE k (s+y,y))‖^2) ≤ R s := by
    have h₁ : IntegrableOn (fun y => ‖transE (localized N) (transferE k (s+y,y))‖^2) angles :=
      angleE_integrable (hg.comp ((transferE_cont k).comp
        ((continuous_const.add continuous_id).prodMk continuous_id)))
    have h₂ : IntegrableOn (fun _ : ℝ => H^2/N^4*F s) angles := angleE_integrable continuous_const
    refine (integral_mono h₁ h₂ (localizedE_pointwise h hk'.le hp hs)).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul,angles,Measure.real,Real.volume_Ico,sub_zero,
      ENNReal.toReal_ofReal (by positivity)] <;> rfl
  refine (arcPairE_shear hg hr hrow).trans ?_
  unfold R
  rw [integral_const_mul,integral_const_mul]
  have h₀ := radialE_row (k:=k/N) (c:=0) (by linarith [(one_le_div hp).mpr hk])
    (by rw [abs_zero]; positivity)
  simp only [sub_zero] at h₀
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀
    (by positivity : 0 ≤ H^2/N^4)) (by positivity : 0 ≤ 2*π)).trans_eq ?_
  unfold locCostE
  field_simp <;> ring

end Helmholtz.P1S5Flow.Perturb
end
