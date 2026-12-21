import Helmholtz.P1RayTests

/-!
Class C, Lemma 5.5, lines 1681–1684. Simultaneous contraction and smoothing
inside the open unit disk. In two dimensions an unnormalized contraction
gives the exact a² Fourier factor. We retain this factor in the estimates.
-/
noncomputable section
namespace Helmholtz.P1RayFourier
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open MeasureTheory FourierTransform Metric Set Real
open scoped ContDiff Convolution Pointwise
set_option maxHeartbeats 900000

def realHat (u : Plane → ℝ) : Plane → ℂ := 𝓕 (fun x => (u x : ℂ))

theorem hat_cont {u : Plane → ℝ} (hu : Integrable u volume) : Continuous (realHat u) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ Plane)
    Real.continuous_fourierChar continuous_inner hu.ofReal

theorem hat_ae {v : Contrast} (hv : Supported v) {f : Plane → ℝ}
    (hf : (v : Plane → ℝ) =ᵐ[volume] f) : ⇑(freq v) =ᵐ[volume] realHat f := by
  let w := Complex.ofRealCLM.compLp v
  have he : ⇑w =ᵐ[volume] (fun x => (f x : ℂ)) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp v,hf] with x hx hx'
    exact hx.trans (congrArg (⇑Complex.ofRealCLM) hx')
  exact (integral_rep w (unit_integrable (complex_supported hv))).trans
    (Filter.Eventually.of_forall (Real.fourier_congr_ae he))

def radial (a : ℝ) (u : Plane → ℝ) (x : Plane) := u (a⁻¹ • x)

theorem radial_integrable {a : ℝ} (ha : 0 < a) {f : Plane → ℝ} (hf : Integrable f volume) :
    Integrable (radial a f) volume :=
  (integrable_comp_smul_iff volume f (inv_ne_zero ha.ne')).mpr hf

theorem radial_hat {a : ℝ} (ha : 0 < a) (f : Plane → ℝ) (ξ : Plane) :
    realHat (radial a f) ξ = (a^2 : ℝ) • realHat f (a • ξ) := by
  unfold realHat
  rw [Real.fourier_eq',Real.fourier_eq']
  have hi := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : Plane => Complex.exp ((↑(-2*π*inner ℝ y (a • ξ)))*Complex.I) • (f y : ℂ)) ha.le
  rw [show Module.finrank ℝ Plane = 2 by simp [Plane]] at hi
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [radial]
  rw [real_inner_smul_right, real_inner_smul_left,mul_inv_cancel_left₀ ha.ne']

def bump : Plane → ℝ := cutoff.normed volume

theorem bump_int : Integrable bump volume := cutoff.integrable_normed

theorem bump_hat_zero : realHat bump 0 = 1 := by
  unfold realHat
  rw [Real.fourier_eq']
  simp [integral_complex_ofReal,bump,cutoff.integral_normed]

theorem bump_hat_bound (ξ : Plane) : ‖realHat bump ξ‖ ≤ 1 := by
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar
    volume (innerₗ Plane) (fun x => (bump x : ℂ)) ξ).trans ?_
  simp only [Complex.norm_real, Real.norm_eq_abs,bump,
    abs_of_nonneg (cutoff.nonneg_normed _)]
  exact cutoff.integral_normed.le

def raw (a t : ℝ) (f : Plane → ℝ) :=
  (radial a f ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] radial t bump)

theorem radial_support {a R : ℝ} (ha : 0 < a) (f : Plane → ℝ)
    (hf : Function.support f ⊆ ball (0:Plane) R) :
    Function.support (radial a f) ⊆ ball (0:Plane) (a*R) := by
  intro x hx
  have hm : a⁻¹ • x ∈ ball (0:Plane) R := hf hx
  rw [mem_ball_zero_iff, norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)] at hm
  exact mem_ball_zero_iff.mpr ((inv_mul_lt_iff₀ ha).mp hm)

theorem radial_bump_support {t : ℝ} (ht : 0 < t) :
    Function.support (radial t bump) ⊆ ball (0:Plane) (t*2) := by
  apply radial_support ht
  exact (cutoff.support_normed_eq (μ := volume)).subset

theorem raw_support {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {f : Plane → ℝ} (hf : Function.support f ⊆ ball (0:Plane) 1) :
    tsupport (raw a t f) ⊆ closedBall (0:Plane) (a+t*2) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := support_convolution_subset
    (ContinuousLinearMap.mul ℝ ℝ) hz
  have h₁ := mem_ball_zero_iff.mp (radial_support ha f hf hx)
  have h₂ := mem_ball_zero_iff.mp (radial_bump_support ht hy)
  rw [mem_closedBall,dist_zero_right]
  exact (norm_add_le x y).trans (by linarith)

theorem raw_smooth {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {f : Plane → ℝ} (hf : Integrable f volume) :
    ContDiff ℝ ∞ (raw a t f) := by
  have hc : HasCompactSupport (radial t bump) :=
    HasCompactSupport.intro (isCompact_closedBall (0:Plane) (t*2))
      (fun x hx => not_ne_iff.mp (fun hn => hx (ball_subset_closedBall (radial_bump_support ht hn))))
  have hs : ContDiff ℝ ∞ (radial t bump) :=
    (cutoff.contDiff_normed (μ := volume)).comp (f := fun x : Plane => t⁻¹ • x) (by fun_prop)
  exact hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (radial_integrable ha hf).locallyIntegrable hs

theorem raw_hat {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {f : Plane → ℝ} (hf : Integrable f volume) (ξ : Plane) :
    realHat (raw a t f) ξ = ((a^2:ℝ) • realHat f (a • ξ)) *
      ((t^2:ℝ) • realHat bump (t • ξ)) := by
  have he : (fun x => (raw a t f x : ℂ)) =
      ((fun x => (radial a f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ,volume]
        fun x => (radial t bump x : ℂ)) := by
    funext z
    unfold raw
    rw [convolution_def,convolution_def,← integral_complex_ofReal]
    simp
  rw [← radial_hat ha,← radial_hat ht,realHat, he]
  exact Real.fourier_mul_convolution_eq (radial_integrable ha hf).ofReal
    (radial_integrable ht bump_int).ofReal ξ

theorem smooth_test {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hm : a + 2*t < 1)
    {f : Plane → ℝ} (hi : Integrable f volume)
    (hf : Function.support f ⊆ ball (0:Plane) 1) :
    ∃ i : Test 1, ∀ᵐ ξ ∂(volume : Measure Plane),
      freq i.val ξ = ((a^2:ℝ) • realHat f (a • ξ)) * realHat bump (t • ξ) := by
  let u := fun z => (t^2)⁻¹ * raw a t f z
  have hd : ContDiff ℝ ∞ u := contDiff_const.mul (raw_smooth ha ht hi)
  have hs : tsupport u ⊆ closedBall (0:Plane) (a+t*2) := by
    apply Set.Subset.trans _ (raw_support ha ht hf)
    apply closure_mono
    exact fun z hz hzero => hz (by simp [u,hzero])
  have hc : HasCompactSupport u :=
    (isCompact_closedBall (0:Plane) _).of_isClosed_subset (isClosed_tsupport _) hs
  have hb := hs.trans (closedBall_subset_ball (show a + t*2 < 1 by linarith))
  have hl : MemLp u 2 volume := hd.continuous.memLp_of_hasCompactSupport hc
  let i : Test 1 := ⟨hl.toLp u,u,hd,hc,hb,hl.coeFn_toLp⟩
  have hsupp : Supported i.val := by
    filter_upwards [hl.coeFn_toLp] with z hz
    intro hr
    change (hl.toLp u) z = 0
    rw [hz]
    exact not_ne_iff.mp (fun hn => hr.not_gt (mem_ball_zero_iff.mp
      (hb (subset_closure (show z ∈ Function.support u from hn)))))
  refine ⟨i,?_⟩
  filter_upwards [hat_ae hsupp hl.coeFn_toLp] with ξ hξ
  rw [hξ]
  have heq : realHat u ξ = ((t^2)⁻¹:ℝ) • realHat (raw a t f) ξ := by
    unfold realHat
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_smul]
    apply integral_congr_ae
    filter_upwards with z
    simp [u,Complex.real_smul]
    ring
  rw [heq,raw_hat ha ht hi, ← mul_smul_comm, inv_smul_smul₀ (by positivity)]

#print axioms smooth_test
#print axioms hat_cont
#print axioms hat_ae
#print axioms radial_integrable
#print axioms radial_hat
#print axioms bump_int
#print axioms bump_hat_zero
#print axioms bump_hat_bound
#print axioms radial_support
#print axioms radial_bump_support
#print axioms raw_support
#print axioms raw_smooth
#print axioms raw_hat
end Helmholtz.P1RayFourier
end
