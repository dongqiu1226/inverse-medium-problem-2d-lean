import Helmholtz.Data
import Helmholtz.P1S6GPSProfile

/-! TeX 2231–2249. Realization of the *same* P1Flow coefficient in
Data.Medium. The open half-ball condition is on the closed support.
The strict lower bound uses the doubled parameter slab. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data
open scoped ContDiff ENNReal
namespace Helmholtz.Instability.P1Flow.Model

variable (M : Model Plane)

def sampleCoefficient (N b : ℝ) := medium M.r (M.Q N) b

structure SmallProfile (n : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ n
  compact : tsupport (fun z => n z - 1) ⊆ Metric.ball 0 (1/2 : ℝ)
  range : ∀ z, 1/2 < n z ∧ n z ≤ 1
  radial : ∀ z, 1 ≤ 2*n z + fderiv ℝ n z z
  small : ∀ z, ‖fderiv ℝ n z‖ ≤ 1/32

variable {n : Plane → ℝ}

theorem SmallProfile.outside (h : SmallProfile n) {z : Plane} (hz : 1/2 ≤ ‖z‖) :
    n z = 1 := by
  apply sub_eq_zero.mp
  apply image_eq_zero_of_notMem_tsupport (f := fun z => n z - 1)
  intro he
  have hh := h.compact he
  rw [Metric.mem_ball,dist_zero_right] at hh
  exact hz.not_gt hh

theorem SmallProfile.lp (h : SmallProfile n) (p : ℝ≥0∞) :
    MemLp (fun z => n z - 1) p volume := by
  apply (h.smooth.continuous.sub continuous_const).memLp_of_hasCompactSupport
  exact (isCompact_closedBall (0:Plane) (1/2)).of_isClosed_subset
    (isClosed_tsupport _) (h.compact.trans Metric.ball_subset_closedBall)

def SmallProfile.realize (h : SmallProfile n) : Medium where
  n := n
  cont := h.smooth.continuous
  pos := fun z => (by norm_num : (0:ℝ) < 1/2).trans (h.range z).1
  exterior := fun _ hz => h.outside ((by norm_num : (1:ℝ)/2 ≤ 1).trans hz)
  l2 := (h.lp 2).toLp _
  linf := (h.lp ∞).toLp _
  l2_ae := (h.lp 2).coeFn_toLp
  linf_ae := (h.lp ∞).coeFn_toLp

theorem coefficient_support (bg : M.Background)
    (hc : tsupport M.r ⊆ Metric.ball 0 (1/2 : ℝ)) (N b : ℝ) :
    tsupport (fun z => M.sampleCoefficient N b z - 1) ⊆ Metric.ball 0 (1/2 : ℝ) := by
  refine Subset.trans (b := tsupport M.r) (closure_minimal ?_ (isClosed_tsupport _)) hc
  intro z hz
  by_contra hn
  have hr : M.r z = 0 := image_eq_zero_of_notMem_tsupport hn
  have hχ : z ∉ tsupport M.χ := fun he => (bg.inside z he).2.ne hr
  change M.sampleCoefficient N b z - 1 ≠ 0 at hz
  exact hz (by simp [sampleCoefficient,medium,hr,(M.q_locally_zero hχ N).1])

theorem coefficient_deriv (N b : ℝ) (z : Plane) :
    fderiv ℝ (M.sampleCoefficient N b) z = fderiv ℝ M.r z + b • fderiv ℝ (M.Q N) z :=
  ((((M.sr.differentiable (by simp)) z).hasFDerivAt.const_add 1).add
    (((M.sq N).differentiable (by simp) z).hasFDerivAt.const_smul b)).fderiv

theorem small_profiles (bg : M.Background)
    (hc : tsupport M.r ⊆ Metric.ball 0 (1/2 : ℝ))
    (hg : ∀ z, ‖fderiv ℝ M.r z‖ ≤ 1/64) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℝ, A ≤ N → ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
      SmallProfile (M.sampleCoefficient N b) := by
  obtain ⟨A,hA,ha⟩ := M.admissible bg
  obtain ⟨C,hC,hr⟩ := ripple_bound M.norm M.sc M.cc 1
  refine ⟨max A (16*C/(1/8)),hA.trans (le_max_left _ _),fun N hN b hb => ?_⟩
  have h₀ := (le_max_left _ _).trans hN
  have hn := hA.trans h₀
  have hu : |b| ≤ 2*(N^3)⁻¹ := by linarith [abs_nonneg b]
  have ad := ha N h₀ b hu
  have ad₂ := ha N h₀ (2*b) (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  refine ⟨(contDiff_const.add M.sr).add (contDiff_const.mul (M.sq N)),
    M.coefficient_support bg hc N b,?_,?_,?_⟩
  · intro z
    refine ⟨?_,(ad.range z).2⟩
    have hl := (ad₂.range z).1
    unfold sampleCoefficient medium
    unfold medium at hl
    linarith [(bg.range z).1]
  · intro z
    have hs := ad.radial z
    rw [push,inner_add_right,real_inner_smul_right,riesz_inner,riesz_inner] at hs
    rw [M.coefficient_deriv,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    exact hs
  · intro z
    have hd : ‖fderiv ℝ (M.Q N) z‖ ≤ C*N := by
      simpa only [Q,norm_iteratedFDeriv_one,pow_one] using hr N hn 1 le_rfl z
    have hs := slab_small (zero_le_one.trans hC) (by norm_num : (0:ℝ)<1/8)
      hn ((le_max_right _ _).trans hN) hu
    rw [M.coefficient_deriv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    linarith [hg z,mul_le_mul_of_nonneg_left hd (abs_nonneg b)]

theorem ripple_lp (N : ℝ) : MemLp (M.Q N) 2 volume :=
  (M.sq N).continuous.memLp_of_hasCompactSupport (M.cq N)

def rippleL2 (N : ℝ) : Contrast := (M.ripple_lp N).toLp _

theorem signed_gap (N a : ℝ) (hp : SmallProfile (M.sampleCoefficient N a))
    (hm : SmallProfile (M.sampleCoefficient N (-a))) :
    energyError hp.realize hm.realize = 2 * |a| * ‖M.rippleL2 N‖ := by
  have he : hp.realize.l2 - hm.realize.l2 = (2*a) • M.rippleL2 N := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub hp.realize.l2 hm.realize.l2,
      Lp.coeFn_smul (2*a) (M.rippleL2 N),hp.realize.l2_ae,hm.realize.l2_ae,
      (M.ripple_lp N).coeFn_toLp] with z hz hs h₁ h₂ hq
    change M.rippleL2 N z = M.Q N z at hq
    rw [hz,hs,Pi.sub_apply,Pi.smul_apply,h₁,h₂,hq,smul_eq_mul]
    change M.sampleCoefficient N a z - 1 - (M.sampleCoefficient N (-a) z - 1) = 2*a*M.Q N z
    unfold sampleCoefficient medium
    ring
  rw [energyError,he,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

#print axioms SmallProfile.outside
#print axioms SmallProfile.lp
#print axioms SmallProfile.realize
#print axioms coefficient_support
#print axioms coefficient_deriv
#print axioms small_profiles
#print axioms ripple_lp
#print axioms signed_gap
end Helmholtz.Instability.P1Flow.Model
end
