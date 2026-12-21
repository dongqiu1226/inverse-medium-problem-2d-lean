import Helmholtz.P1RayFourier

/-!
Class C, Lemma 5.5, lines 1667–1672.
Translation of the Fourier transform of a fixed smooth cutoff, multiplied
by a half derivative, is norm-continuous in L². The dominating function
is uniform over a neighborhood, not over all frequencies.
-/
noncomputable section
namespace Helmholtz.P1RayFourier
open Helmholtz.Data MeasureTheory FourierTransform SchwartzMap Real Filter
open scoped Topology

set_option maxHeartbeats 1000000

def rootWeight (η : Plane) := √(√(1+(2*π*‖η‖)^2))

theorem root_continuous : Continuous rootWeight := by unfold rootWeight; fun_prop

theorem root_bound (η : Plane) : rootWeight η ≤ (1 + 2*π)*(1+‖η‖) := by
  let t := 2*π*‖η‖
  have ht : 0 ≤ t := by unfold t; positivity
  have h : √(1+t^2) ≤ 1 + t := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  refine le_trans (b := 1+t) ?_ (by unfold t; nlinarith [Real.pi_pos,norm_nonneg η])
  unfold rootWeight
  rw [Real.sqrt_le_left (by positivity)]
  change √(1+t^2) ≤ (1+t)^2
  nlinarith

def kernel (ξ η : Plane) := rootWeight η • 𝓕 (window 0) (η-ξ)

theorem kernel_continuous : Continuous (fun x : Plane × Plane => kernel x.1 x.2) :=
  (root_continuous.comp continuous_snd).smul
    ((𝓕 (window 0)).continuous.comp (continuous_snd.sub continuous_fst))

theorem kernel_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ ξ : Plane, ‖ξ‖ ≤ R → ∀ η : Plane, ‖kernel ξ η‖ ≤ C / (1+‖η‖)^2 := by
  let f := 𝓕 (window 0)
  obtain ⟨M,hM⟩ : ∃ M : ℝ, ∀ z : Plane, (1+‖z‖)^3 * ‖f z‖ ≤ M := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (3,0)) (k := 3) (n := 0) le_rfl le_rfl f
    refine ⟨2 ^ (3:ℕ) * ((Finset.Iic ((3,0):ℕ × ℕ)).sup
      (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f, fun z => ?_⟩
    simpa only [norm_iteratedFDeriv_zero] using h z
  refine ⟨(1+2*π)*(1+R)^3*M, ?_⟩
  intro ξ hx η
  have h₁ : 1+‖η‖ ≤ (1+R)*(1+‖η-ξ‖) := by
    nlinarith [norm_sub_le η ξ, norm_le_norm_sub_add η ξ, norm_nonneg (η-ξ)]
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (show 0 ≤ 1+‖η‖ by positivity) h₁ 3) (norm_nonneg (f (η-ξ)))
  rw [mul_pow,mul_assoc] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (hM _) (by positivity))
  rw [le_div_iff₀ (by positivity),kernel,norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ rootWeight η by unfold rootWeight; positivity)]
  calc
    _ ≤ (1+2*π)*(1+‖η‖) * ‖f (η-ξ)‖ * (1+‖η‖)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (root_bound η) (norm_nonneg _))
        (sq_nonneg _)
    _ = (1+2*π) * ((1+‖η‖)^3 * ‖f (η-ξ)‖) := by ring
    _ ≤ _ := by rw [mul_assoc (1+2*π) ((1+R)^3)]; gcongr

theorem envelope_integrable (C : ℝ) :
    Integrable (fun η : Plane => (C / (1+‖η‖)^2)^2) volume := by
  have hi : Integrable (fun η : Plane => (1+‖η‖)^(-(4:ℝ))) volume :=
    integrable_one_add_norm (by norm_num [Plane])
  refine (hi.const_mul (C^2)).congr (Eventually.of_forall ?_)
  intro η
  dsimp only
  rw [Real.rpow_neg (by positivity), show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.rpow_natCast]
  field_simp

theorem kernel_mem (ξ : Plane) : MemLp (kernel ξ) 2 volume := by
  have hc : Continuous (kernel ξ) := (root_continuous.smul ((𝓕 (window 0)).continuous.comp (continuous_id.sub continuous_const)))
  obtain ⟨C,hC⟩ := kernel_bound ‖ξ‖ (norm_nonneg _)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  refine (envelope_integrable C).mono' (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall ?_)
  intro η
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC ξ le_rfl η) 2

def packet (ξ : Plane) : Wave := (kernel_mem ξ).toLp _

theorem packet_ae (ξ : Plane) : ⇑(packet ξ) =ᵐ[volume] kernel ξ :=
  (kernel_mem ξ).coeFn_toLp

theorem packet_continuous : Continuous packet := by
  rw [continuous_iff_continuousAt]
  intro ξ
  obtain ⟨C,hC⟩ := kernel_bound (‖ξ‖+1) (by positivity)
  let F (x η : Plane) := ‖kernel x η - kernel ξ η‖^2
  have hs : ContinuousAt (fun x => ∫ η, F x η) ξ := by
    refine continuousAt_of_dominated ?_ ?_ (envelope_integrable (2*C)) ?_
    · filter_upwards with x
      have hf : Continuous (F x) := by
        have hk (a : Plane) : Continuous (kernel a) :=
          (root_continuous.smul ((𝓕 (window 0)).continuous.comp (continuous_id.sub continuous_const)))
        exact ((hk x).sub (hk ξ)).norm.pow 2
      exact hf.aestronglyMeasurable
    · filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖ξ‖ < ‖ξ‖+1 by linarith))] with x hx
      filter_upwards with η
      dsimp only [F]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply (norm_sub_le _ _).trans
      linarith only [hC x hx.le η,hC ξ (by linarith) η,
        show (2*C)/(1+‖η‖)^2 = 2*(C/(1+‖η‖)^2) by ring]
    · filter_upwards with η
      have hk : Continuous (fun x => kernel x η) :=
        (continuous_const (y := rootWeight η)).smul
          ((𝓕 (window 0)).continuous.comp ((continuous_const (y := η)).sub continuous_id))
      exact ((hk.sub continuous_const).norm.pow 2).continuousAt
  have eq : (fun x => ∫ η, F x η) = fun x => dist (packet x) (packet ξ)^2 := by
    funext x
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (packet x) (packet ξ),packet_ae x,packet_ae ξ] with η h hx hξ
    rw [h,Pi.sub_apply,hx,hξ,real_inner_self_eq_norm_sq]
  rw [eq] at hs
  have hd : ContinuousAt (fun x => dist (packet x) (packet ξ)) ξ := by
    simpa only [Real.sqrt_sq dist_nonneg] using hs.sqrt
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa using hd.tendsto)

#print axioms root_continuous
#print axioms root_bound
#print axioms kernel_continuous
#print axioms kernel_bound
#print axioms envelope_integrable
#print axioms kernel_mem
#print axioms packet_ae
#print axioms packet_continuous
end Helmholtz.P1RayFourier
end
