import HourEResponses

/-! Localize the cut estimate at the constant medium. Its distance
from each of the two perturbations is controlled in C¹ by the
amplitude alone. This eliminates the class compactness assumption
for the lower examples, independently of the upper bounds. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set Filter Helmholtz.Data
open Helmholtz.Concentration.Shortening (metricHessian)
open Helmholtz.Concentration.Shortening.Rounding (Positive)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (Bounds NearBall robust_ball)
open Helmholtz.Concentration.Virial (force force_inner)
open Helmholtz.WaveWindow.Control (Eligible LocalThree shiftRadius smooth_radius along
  along_second radius_deriv linear_deriv local_operator cut_from_canonical disk_unique)
open Helmholtz.HourD (ClassicalFacts)
open scoped Topology ContDiff Real
set_option maxHeartbeats 2400000

theorem flatE_hessian (x y : Plane) :
    metricHessian 1 shiftRadius x y = ‖y‖^2 := by
  have h (z : Plane) : fderiv ℝ shiftRadius z y = inner ℝ z y :=
    (along (smooth_radius.differentiable (by simp)) z y).unique (radius_deriv z y)
  have ht := along_second smooth_radius x y
  simp only [h] at ht
  have hh := ht.unique (linear_deriv x y)
  have hd : fderiv ℝ (1 : Plane → ℝ) x = 0 := by
    change fderiv ℝ (fun _ : Plane => (1:ℝ)) x = _
    simp
  have hz : force 1 x = 0 := by
    have he := force_inner 1 x (force 1 x)
    rw [hd,ContinuousLinearMap.zero_apply,mul_zero,real_inner_self_eq_norm_sq] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  simp [metricHessian,hd,hz,hh]

theorem flatE_local : LocalThree 1 := by
  let η : ContDiffBump (0:Plane) := ⟨4,5,by norm_num,by norm_num⟩
  let f := fun x : Plane => η x * shiftRadius x
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul smooth_radius
  have hs : HasCompactSupport f := η.hasCompactSupport.mul_right
  have hjet : Bounds 1 1 := by
    refine ⟨le_rfl,fun _ => zero_lt_one,fun _ => le_rfl,fun _ => by simp,?_⟩
    intro x
    change ‖fderiv ℝ (fun _ : Plane => (1:ℝ)) x‖ ≤ 1
    simp
  have hpos (x : Plane) (hx : ‖x‖ ≤ 3) : Positive 1 f 1 x := by
    have h : Positive 1 shiftRadius 1 x := by
      refine ⟨⟨Eventually.of_forall (smooth_radius.differentiable (by simp)),
        (contDiff_infty_iff_fderiv.mp smooth_radius).2.differentiable (by simp) x⟩,?_⟩
      intro y
      rw [one_mul,flatE_hessian]
    apply h.transfer
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖x‖ < 4 by linarith))] with z hz
    have he : z ∈ Metric.closedBall (0:Plane) η.rIn := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (show ‖z‖ < 4 from hz).le
    rw [show f z = η z * shiftRadius z from rfl,η.one_of_mem_closedBall he,one_mul]
  obtain ⟨δ,c,hδ,hc,h⟩ := robust_ball hjet (by norm_num : (0:ℝ) ≤ 3) zero_lt_one hpos
  exact ⟨f,δ,c,hf,hs,hδ,hc,fun n hn => (h n hn).2⟩

variable {δ s N m A : ℝ} {n : Medium} {f : Plane → ℝ}

theorem scaledE_near (hn : 1 ≤ N) (hm : 1 ≤ m) (hA : 0 < A)
    (hs : |s| * A ≤ min (1/2) δ) (hf : scaled f 1 A N⁻¹ 0)
    (he : n.n = signed f N s m) :
    Eligible (1/2) n.n ∧ NearBall 1 n.n 3 δ := by
  have hp := zero_lt_one.trans_le hn
  have h := scaled.amplitude (l:=0) hf (inv_pos.mpr hp) s m
  rw [Real.inv_rpow hp.le,← Real.rpow_neg hp.le] at h
  have hc : scaled (fun z => n.n z-1) 1 (|s| * A) N⁻¹ m := by
    rw [he]
    exact h
  have hu : ContDiff ℝ 1 n.n := by
    simpa only [sub_add_cancel,Nat.cast_one] using
      (hc.1.add (contDiff_const (c:=(1:ℝ))))
  have hsmall (i : ℕ) (hi : i ≤ 1) (z : Plane) :
      ‖iteratedFDeriv ℝ i (fun x => n.n x-1) z‖ ≤ min (1/2) δ := by
    have hi' : (i:ℝ) ≤ 1 := by exact_mod_cast hi
    exact (hc.2 i hi z).trans ((mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ hn)
        (sub_nonneg.mpr (hi'.trans hm)))).trans hs)
  have hval (z : Plane) : |n.n z-1| ≤ min (1/2) δ := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hsmall 0 (by decide) z
  refine ⟨⟨hu,fun x => ?_,fun x hx => n.exterior x (by linarith)⟩,?_⟩
  · linarith [(abs_le.mp ((le_min_iff.mp (hval x)).1)).1]
  · intro x _
    refine ⟨(le_min_iff.mp (hval x)).2,?_⟩
    have h₁ := (le_min_iff.mp (hsmall 1 le_rfl x)).2
    have hd : fderiv ℝ (fun y => n.n y-1) x = fderiv ℝ n.n x :=
      (((hu.differentiable one_ne_zero) x).hasFDerivAt.sub_const 1).fderiv
    rw [norm_iteratedFDeriv_one,hd] at h₁
    change ‖fderiv ℝ n.n x-fderiv ℝ (fun _ : Plane => (1:ℝ)) x‖ ≤ δ
    simpa using h₁

theorem cutProfilesE_flat {H : Helmholtz.Radial.Profile} (c : ClassicalFacts H)
    (S : Set Medium) (hm : 1 ≤ m) : cutProfilesE S m := by
  obtain ⟨δ,K,C,hδ,hK,hC,hu⟩ := local_operator c.integration
    (by norm_num : (0:ℝ)<1/2) contDiff_const flatE_local 8
  obtain ⟨A,hA,hf⟩ := profile_scales 1
  refine ⟨C,min (1/2) δ / A,K,hC,by positivity,?_⟩
  intro a _ ha N hn k hk n _ s hs he
  have hsmall : |s| * A ≤ min (1/2) δ := by rw [hs]; exact (le_div_iff₀ hA).mp ha
  have hm' : Eligible (1/2) n.n ∧ NearBall 1 n.n 3 δ := by
    rcases he with h|h
    · exact scaledE_near hn hm hA hsmall (hf N hn).1 h
    · exact scaledE_near hn hm hA hsmall (hf N hn).2 h
  have hp := hK.trans_le hk
  obtain ⟨R,hR⟩ := c.solvable n.n hm'.1.1 n.pos hm'.1.2.2 k hp
  refine ⟨hm'.1.1,R,cut_from_canonical (disk_unique c.unique) hR
    (by norm_num : (0:ℝ)<1/2) hm'.1 hp (by norm_num) (by norm_num) (by norm_num),?_⟩
  rw [le_div_iff₀ hp,mul_comm]
  exact hu n.n hm'.1 hm'.2 k hk R hR

theorem profileEstimatesE {H : Helmholtz.Radial.Profile} {F : Forward} {B β ε : ℝ}
    {l : ℕ} (c : ClassicalFacts H) (hB : 1/2 < B) (hm : 5 ≤ (l:ℝ)+β)
    (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (h : Helmholtz.Acoustic.ForwardProblem (smallClass l β ε) F) :
    ∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ W : ℝ, W₀ ≤ W → ProfileEstimates B W F l β ε :=
  physicalProfilesE c hB hm hb hv he h (cutProfilesE_flat c _ (by linarith))

end Helmholtz.P1S5Flow.Perturb
end
