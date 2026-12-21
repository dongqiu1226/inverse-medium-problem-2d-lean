import WFB3PerturbScales

/-!
Lines 2110–2114. A quarter-period shift inside the fixed plateau
gives a uniform L² lower bound, without asymptotic averaging.
The L∞ norm of the localized example is tested at the center using
continuity and the full support of volume.
-/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Helmholtz.Data Set Filter Metric MeasureTheory
open scoped Topology ENNReal ContDiff
set_option maxHeartbeats 1200000

def core := closedBall (0:Plane) (1/8)

theorem core_positive : 0 < volume.real core :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ (by norm_num : (0:ℝ) < 1/8)).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

theorem quarter_shift {N : ℝ} (hN : 4*Real.pi ≤ N) :
    ∃ w : Plane, ∀ z ∈ core,
      (oscillatory N z)^2 + (oscillatory N (z+w))^2 = 1 := by
  have hn : 0 < N := by linarith [Real.pi_pos]
  let t := Real.pi / (2*N)
  let w : Plane := !₂[t,0]
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/8 := (div_le_iff₀ (by positivity : 0 < 2*N)).mpr (by linarith)
  have hw : ‖w‖ ≤ 1/8 := by
    have hs : ‖w‖^2 = t^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp [w,Real.norm_eq_abs]
    nlinarith [norm_nonneg w]
  refine ⟨w,?_⟩
  intro z hz
  have hz' : ‖z‖ ≤ 1/8 := mem_closedBall_zero_iff.mp hz
  have hp : profile z = 1 := profile.one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr (hz'.trans (by norm_num [profile])))
  have hp' : profile (z+w) = 1 := by
    apply profile.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right]
    change _ ≤ (1:ℝ)/4
    linarith [norm_add_le z w]
  have harg : N*(z+w) 0 = N*z 0 + Real.pi/2 := by
    change N*(z 0 + Real.pi/(2*N)) = _
    field_simp
  rw [oscillatory,oscillatory,hp,hp',one_mul,one_mul,harg,Real.cos_add_pi_div_two,
    neg_sq,add_comm,Real.sin_sq_add_cos_sq]

theorem oscillatory_mass {N : ℝ} (hN : 4*Real.pi ≤ N) :
    volume.real core / 2 ≤ ∫ z, (oscillatory N z)^2 := by
  let g := fun z => (oscillatory N z)^2
  obtain ⟨w,hw⟩ := quarter_shift hN
  have hc : Continuous (oscillatory N) :=
    profile.continuous.mul (by fun_prop)
  have hs : HasCompactSupport (oscillatory N) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (oscillatory_support N)
  have hi : Integrable g volume := by
    simpa only [g,pow_two] using! (hc.mul hc).integrable_of_hasCompactSupport (hs.mul_right (f' := oscillatory N))
  have hs' : Integrable (fun z => g (z+w)) volume :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving
      (measurePreserving_add_right (volume : Measure Plane) w))
  have ht : Integrable (fun z => g z + g (z+w)) volume := hi.add hs'
  have h1 : volume.real core ≤ ∫ z, g z + g (z+w) := by
    calc
      _ = ∫ _z in core, (1:ℝ) := by rw [setIntegral_const,smul_eq_mul,mul_one]
      _ ≤ ∫ z in core, g z + g (z+w) :=
        setIntegral_mono_on (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
          ht.integrableOn measurableSet_closedBall (fun z hz => (hw z hz).ge)
      _ ≤ _ := setIntegral_le_integral ht
        (Eventually.of_forall fun z => add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [integral_add hi hs',integral_add_right_eq_self] at h1
  change _ ≤ ∫ z, g z
  linarith

theorem pointwise_uniform (u v : Medium) (z : Plane) :
    ‖u.n z-v.n z‖ ≤ uniformError u v := by
  let A := uniformError u v
  have hu : ∀ᵐ z ∂(volume : Measure Plane), ‖(u.linf-v.linf) z‖ ≤ A := by
    have h := ae_le_lpNorm_exponent_top (Lp.memLp (u.linf-v.linf))
    rwa [← toReal_eLpNorm (Lp.memLp (u.linf-v.linf)).aestronglyMeasurable,← Lp.norm_def] at h
  have hm : (fun x => max ‖u.n x-v.n x‖ A) = (fun _ => A) := by
    apply (Continuous.ae_eq_iff_eq (volume : Measure Plane)
      ((u.cont.sub v.cont).norm.max continuous_const) continuous_const).mp
    filter_upwards [hu,u.linf_ae,v.linf_ae,Lp.coeFn_sub u.linf v.linf] with x hx hi hj hsub
    rw [hsub,Pi.sub_apply,hi,hj,sub_sub_sub_cancel_right] at hx
    exact max_eq_right hx
  exact (le_max_left _ _).trans_eq (congrFun hm z)

#print axioms core_positive
#print axioms quarter_shift
#print axioms oscillatory_mass
#print axioms pointwise_uniform
end Helmholtz.P1S5Flow.Perturb
end
