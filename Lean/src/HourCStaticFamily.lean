import HourCStaticGeometry

/-!
Bounded sets of test symbols for the dilated left calculus.
Parameter and time are ordinary compact variables. The flag
'complement' treats the expanding exterior wall and the moving
interior walls in the same estimates.
-/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}

abbrev Param := Pair × ℝ
abbrev Path := ℝ → Pair → ℝ

structure Family where
  raw : Param → Path
  complement : Bool
  parameters : Set Param
  times : Set ℝ
  compact : IsCompact parameters
  interval : IsCompact times
  smooth : ContDiff ℝ ∞ (fun q : (Param × ℝ) × Pair => raw q.1.1 q.1.2 q.2)
  support : ∀ θ ∈ parameters, ∀ s : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ᶠ y in 𝓝 (θ,s), Limited R (raw y.1 y.2)
  positive : ∀ θ s z, 0 ≤ if complement then 1 - raw θ s z else raw θ s z

namespace Family
variable (A : Family)

def test (θ : Param) : Path := fun s z =>
  if A.complement then 1 - A.raw θ s z else A.raw θ s z

def quant (h : ℝ) (θ : Param) (s : ℝ) :=
  if A.complement then (1:Op) - action h (A.raw θ s) else action h (A.raw θ s)

def rate (h : ℝ) (θ : Param) (s : ℝ) := deriv (A.quant h θ) s

def Region (θ : Param) (s : ℝ) := θ ∈ A.parameters ∧ s ∈ A.times

theorem path_smooth (θ : Param) : ContDiff ℝ ∞ (Function.uncurry (A.raw θ)) :=
  A.smooth.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)

theorem test_smooth (θ : Param) : ContDiff ℝ ∞ (Function.uncurry (A.test θ)) := by
  by_cases h : A.complement = true
  · unfold test
    simpa only [h,if_true,Function.uncurry] using!
      (contDiff_const (c := (1:ℝ))).sub (A.path_smooth θ)
  unfold test
  simpa only [if_neg h,Function.uncurry] using! A.path_smooth θ

theorem rate_spec (hh : 0 < h) {θ : Param} (hθ : θ ∈ A.parameters) (s : ℝ) :
    HasDerivAt (A.quant h θ) (A.rate h θ s) s := by
  obtain ⟨R,hR,hk⟩ := A.support θ hθ s
  have hu : ∀ᶠ y in 𝓝 s, Limited R (A.raw θ y) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hk
  have hd := action_derivative (A.path_smooth θ) hR hh hu
  apply DifferentiableAt.hasDerivAt
  by_cases h : A.complement = true
  · unfold quant
    simpa only [h,if_true] using! (hd.const_sub (1:Op)).differentiableAt
  unfold quant
  simpa only [if_neg h] using! hd.differentiableAt

theorem rate_gram (hh : 0 < h) {θ : Param} (hθ : θ ∈ A.parameters) (s : ℝ) :
    HasDerivAt (fun t => gram (A.quant h θ t))
      ((A.rate h θ s)† * A.quant h θ s + (A.quant h θ s)† * A.rate h θ s) s := by
  let : StarModule ℝ Op :=
    ⟨fun r L => by
      rw [star_trivial r,← algebraMap_smul ℂ r,← algebraMap_smul ℂ r,star_smul]
      simp⟩
  have hd := A.rate_spec hh hθ s
  simpa only [gram,star_eq_adjoint,Pi.mul_def] using! hd.star.mul hd

end Family

def innerRaw (x : Pair) (r b g : ℝ) (θ : Param) : Path :=
  P1S4Principal.ball x θ.1 θ.2 r b g

set_option maxHeartbeats 800000 in
theorem inner_smooth (x : Pair) (r b g : ℝ) :
    ContDiff ℝ ∞ (fun q : (Param × ℝ) × Pair => innerRaw x r b g q.1.1 q.1.2 q.2) := by
  let f := fun q : (Param × ℝ) × Pair => ((x,q.1.1.1),q.1.2-q.1.1.2)
  have hd : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have he (q : (Param × ℝ) × Pair) :
      innerRaw x r b g q.1.1 q.1.2 q.2 = moving r b g (f q) q.2 := by
    simp only [innerRaw,moving,P1S4Principal.ball,argument,P1S4Principal.center,radius,f,sub_zero,zero_sub,neg_sub]
  simp_rw [he]
  have hd₂ : ContDiff ℝ ∞ (fun q : (Param × ℝ) × Pair => (f q, q.2)) := hd.prodMk contDiff_snd
  simpa only [Function.comp_def, Function.uncurry] using (smooth_moving r b g).comp hd₂

theorem inner_support (x : Pair) (r b : ℝ) {g : ℝ} (hg : 0 < g) (θ : Param) (s : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ y in 𝓝 (θ,s), Limited R (innerRaw x r b g y.1 y.2) := by
  let f := fun y : Param × ℝ => ((x,y.1.1),y.2-y.1.2)
  have hd : Continuous (fun y => extent r b (f y)) := by
    unfold extent f P1S4Principal.center radius
    fun_prop
  have hp : 0 ≤ extent r b (f (θ,s)) := add_nonneg (abs_nonneg _) (norm_nonneg _)
  refine ⟨extent r b (f (θ,s))+1,by positivity,?_⟩
  filter_upwards [hd.continuousAt.eventually
    (Iio_mem_nhds (lt_add_one (extent r b (f (θ,s)))))] with y hy
  have he : innerRaw x r b g y.1 y.2 = moving r b g (f y) := by
    funext z
    simp only [innerRaw,moving,P1S4Principal.ball,argument,P1S4Principal.center,radius,f,sub_zero,zero_sub,neg_sub]
  rw [he]
  exact (moving_support _ _ _ hg).extend hy.le

def innerFamily (x V : Pair) (hd : 0 < d) (v : ℝ) (N i : ℕ) : Family where
  raw := innerRaw x (base (d^2) N i) (pace d v) (P1S4Principal.gap (d^2) N)
  complement := false
  parameters := Metric.closedBall (0:Pair) ‖V‖ ×ˢ Icc 0 d
  times := Icc 0 d
  compact := (isCompact_closedBall _ _).prod isCompact_Icc
  interval := isCompact_Icc
  smooth := inner_smooth _ _ _ _
  support θ _ s := inner_support _ _ _ (gap_pos (sq_pos_of_pos hd) N) θ s
  positive _ _ _ := Real.smoothTransition.nonneg _

def node (Y : Pair → Pair) (x : Pair) (t d : ℝ) : Param :=
  (signed t (Y x),duration t d)

theorem inner_region (x : Pair) (Y : Pair → Pair) (hd : 0 < d)
    (hs : s ∈ Icc 0 (duration t d)) (v : ℝ) (N i : ℕ) :
    (innerFamily x (Y x) hd v N i).Region (node Y x t d) s := by
  have ht := duration_bound hd t
  exact ⟨⟨by rw [Metric.mem_closedBall,dist_zero_right];exact signed_norm _ _,ht⟩,
    hs.1,hs.2.trans ht.2⟩

set_option maxHeartbeats 800000 in
def outerFamily (hR : 0 < R) (b T : ℝ) (N i : ℕ) : Family where
  raw _ := disk R b T N i
  complement := true
  parameters := {0}
  times := Icc 0 T
  compact := isCompact_singleton
  interval := isCompact_Icc
  smooth := by
    have hg : ContDiff ℝ ∞ (fun q : (Param × ℝ) × Pair => (T - q.1.2, q.2)) := by fun_prop
    simpa only [Function.comp_def, Function.uncurry, disk, shell] using
      (ball_smooth 0 0 T (base R N (N-i)) b (P1S4Principal.gap R N)).comp hg
  support θ _ s := by
    obtain ⟨r,hr,hk⟩ := ball_limited 0 0 T (base R N (N-i)) b (T-s) (gap_pos hR N)
    refine ⟨r,hr,?_⟩
    have hc : Continuous (fun y : Param × ℝ => T - y.2) := continuous_const.sub continuous_snd
    have ht : Tendsto (fun y : Param × ℝ => T - y.2) (𝓝 (θ,s)) (𝓝 (T-s)) := hc.continuousAt
    exact ht.eventually hk
  positive _ _ _ := sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem outer_region (hR : 0 < R) (hs : s ∈ Icc 0 T) (b : ℝ) (N i : ℕ) :
    (outerFamily hR b T N i).Region 0 s := ⟨mem_singleton _,hs⟩

#print axioms inner_region
#print axioms outer_region
#print axioms Family.rate_gram
end Helmholtz.StaticConstruction
end
