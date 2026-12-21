import Helmholtz.P1S4FixedRow
import Helmholtz.P1S4Bundled
import Helmholtz.P1S4SweptBoxes

/-! Lemma 4.2, C. Physical left quantization of a smooth
phase-space test. The explicit h⁻¹ bound below is only used
for differentiation at fixed h. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol Helmholtz.P1S4Actual
open Helmholtz.P1S4Rows Helmholtz.P1S4Mode Helmholtz.P1S4Mean
open scoped Real ContDiff
namespace Helmholtz.P1S4Test

def action (h : ℝ) (a : Pair → ℝ) := fixedOp (Function.curry a) h

structure Limited (R : ℝ) (a : Pair → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  vanish : ∀ z, R < ‖z‖ → a z = 0

variable {R h M : ℝ} {a b : Pair → ℝ}

theorem Limited.pure (ha : Limited R a) : Pure (Function.curry a) := by
  refine ⟨ha.smooth,?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Pair) R)
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun he => hz (ha.vanish _ he)

theorem Limited.sub (ha : Limited R a) (hb : Limited R b) : Limited R (a-b) :=
  ⟨ha.smooth.sub hb.smooth,fun z hz => by rw [Pi.sub_apply,ha.vanish z hz,hb.vanish z hz,sub_self]⟩

theorem Limited.smul (ha : Limited R a) (c : ℝ) : Limited R (c • a) :=
  ⟨contDiff_const.smul ha.smooth,fun z hz => by rw [Pi.smul_apply,ha.vanish z hz,smul_zero]⟩

def integrand (h : ℝ) (a : Pair → ℝ) (f : State) (x ξ : Plane) :=
  mode x ξ * (a (x,(2*π*h) • ξ):ℂ) * (𝓕 f : State) ξ

theorem Limited.eval (ha : Limited R a) (hh : 0 < h) (f : State) :
    ∀ᵐ x ∂volume, Integrable (integrand h a f x) ∧
      action h a f x = ∫ ξ, integrand h a f x ξ := by
  obtain ⟨_,_,ht⟩ := budget ha.pure.smooth ha.pure.compact
  filter_upwards [(ha.pure.realizes hh).acts f] with x hx
  exact ⟨ht.integrable hh _ _,hx.trans (ha.pure.pairs hh x f)⟩

theorem action_sub (hh : 0 < h) (ha : Limited R a) (hb : Limited R b) :
    action h (a-b) = action h a - action h b := by
  ext f : 1
  apply Lp.ext
  filter_upwards [(ha.sub hb).eval hh f, ha.eval hh f,hb.eval hh f,
    Lp.coeFn_sub (action h a f) (action h b f)] with x h₁ h₂ h₃ hx
  change action h (a-b) f x = (action h a f-action h b f) x
  rw [hx,Pi.sub_apply,h₁.2,h₂.2,h₃.2,← integral_sub h₂.1 h₃.1]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [integrand,Pi.sub_apply,Complex.ofReal_sub,mul_sub,sub_mul]

theorem action_smul (hh : 0 < h) (ha : Limited R a) (c : ℝ) :
    action h (c • a) = c • action h a := by
  ext f : 1
  apply Lp.ext
  filter_upwards [(ha.smul c).eval hh f,ha.eval hh f,
    Lp.coeFn_smul c (action h a f)] with x h₁ h₂ hx
  change action h (c • a) f x = (c • action h a f) x
  rw [hx,Pi.smul_apply,h₁.2,h₂.2,← integral_smul]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [integrand,Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
  ring

#print axioms Limited.pure
#print axioms Limited.sub
#print axioms Limited.smul
#print axioms Limited.eval
#print axioms action_sub
#print axioms action_smul
end Helmholtz.P1S4Test
end

/-! Lemma 4.2, C. Continuity from the sup norm on one fixed
compact phase-space box into the physical operator norm. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol Helmholtz.P1S4Actual
open Helmholtz.P1S4Rows Helmholtz.P1S4Mode Helmholtz.P1S4Mean
open scoped Real ContDiff
namespace Helmholtz.P1S4Test

variable {R h M : ℝ} {a : Pair → ℝ}

theorem Limited.frequency (ha : Limited R a) (hh : 0 < h)
    (f : State) (x ξ : Plane) (hξ : ξ ∉ closedBall 0 (R/h)) :
    integrand h a f x ξ = 0 := by
  have he : R < ‖(x,(2*π*h) • ξ)‖ := by
    rw [mem_closedBall,dist_zero_right] at hξ
    have hv := (div_lt_iff₀ hh).mp (lt_of_not_ge hξ)
    refine lt_of_lt_of_le ?_ (norm_snd_le _)
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc]
    exact hv.trans_le (by rw [mul_comm ‖ξ‖]; exact
      le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three]))
  rw [integrand,ha.vanish _ he,Complex.ofReal_zero,mul_zero,zero_mul]

theorem Limited.point (ha : Limited R a) (hr : 0 < R) (hh : 0 < h) (hm : 0 ≤ M)
    (hb : ∀ z, ‖a z‖ ≤ M) (f : State) (x : Plane) :
    ‖∫ ξ, integrand h a f x ξ‖ ≤ M * (R/h*Real.sqrt unitArea*‖f‖) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=closedBall 0 (R/h)) (f:=integrand h a f x) (ha.frequency hh f x)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (Lp.memLp (𝓕 f : State)).norm.locallyIntegrable (by norm_num)
    |>.integrableOn_isCompact (isCompact_closedBall 0 (R/h))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hi.const_mul M) ?_).trans ?_
  · filter_upwards with ξ
    rw [integrand,norm_mul,norm_mul,mode_norm,one_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (cut_mass f (div_pos hr hh)) hm

theorem Limited.norm (ha : Limited R a) (hr : 0 < R) (hh : 0 < h) (hm : 0 ≤ M)
    (hb : ∀ z, ‖a z‖ ≤ M) :
    ‖action h a‖ ≤ (R/h * Real.sqrt unitArea * ‖test 0 R‖) * M := by
  apply opNorm_le_bound _ (by positivity)
  intro f
  let C := M * (R/h*Real.sqrt unitArea*‖f‖)
  have hc : 0 ≤ C := by unfold C; positivity
  have hu : ‖action h a f‖ ≤ ‖C • test 0 R‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ha.eval hh f,Lp.coeFn_smul C (test 0 R),P1S4Mean.value 0 R]
      with x hx hy hz
    rw [hx.2,hy,Pi.smul_apply,hz]
    by_cases he : x ∈ closedBall 0 R
    · rw [indicator_of_mem he,norm_smul,norm_one,mul_one,Real.norm_of_nonneg hc]
      exact ha.point hr hh hm hb f x
    have hzero : integrand h a f x = 0 := by
      funext ξ
      rw [mem_closedBall,dist_zero_right] at he
      have hu := (lt_of_not_ge he).trans_le (norm_fst_le (x,(2*π*h) • ξ))
      simp [integrand,ha.vanish _ hu]
    simp only [hzero,Pi.zero_apply,integral_zero,norm_zero]
    exact norm_nonneg _
  refine hu.trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg hc]
  unfold C
  ring

#print axioms Limited.frequency
#print axioms Limited.point
#print axioms Limited.norm
end Helmholtz.P1S4Test
end

/-! Lemma 4.2, C. The exact derivative of the physical
left quantization of any jointly smooth symbol with locally
uniform compact support. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Bundle
open Helmholtz.P1S4Mean
open scoped Real ContDiff
namespace Helmholtz.P1S4Test

def partialTime (a : ℝ → Pair → ℝ) (t : ℝ) (z : Pair) := partialD a t z 1

variable {R h t : ℝ} {a : ℝ → Pair → ℝ}

theorem partial_limited (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (hk : ∀ᶠ s in 𝓝 t, Limited R (a s)) :
    Limited R (partialTime a t) := by
  refine ⟨?_,?_⟩
  · exact ((partial_smooth ha).comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  intro z hz
  have he : (fun s => a s z) =ᶠ[𝓝 t] (fun _ => 0) :=
    hk.mono fun s hs => hs.vanish z hz
  rw [partialTime,partialD,he.fderiv_eq]
  simp

set_option maxHeartbeats 700000 in
theorem action_derivative (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (hr : 0 < R) (hh : 0 < h) (hk : ∀ᶠ s in 𝓝 t, Limited R (a s)) :
    HasDerivAt (fun s => action h (a s)) (action h (partialTime a t)) t := by
  let K := closedBall (0:Pair) R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let g := bundle K a ha.continuous
  let b := transpose (bundle K (partialD a) (partial_smooth ha).continuous t) 1
  have hd : HasDerivAt g b t := (P1S4Bundle.derivative (K:=K) ha t).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero] at hd ⊢
  let C := R/h * Real.sqrt unitArea * ‖test 0 R‖
  have ht : Tendsto (fun s => t+s) (𝓝[≠] (0:ℝ)) (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=t)).add
      (show Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (show Tendsto (fun s => C * ‖s⁻¹ • (g (t+s)-g t) - b‖) (𝓝[≠] 0) (𝓝 0) by
      simpa only [mul_zero] using hd.const_mul C)
  have h₀ := hk.self_of_nhds
  have h₁ := partial_limited ha hk
  filter_upwards [ht.eventually hk] with s hs
  let G := s⁻¹ • (g (t+s)-g t) - b
  let A := s⁻¹ • (a (t+s)-a t) - partialTime a t
  have hA : Limited R A := ((hs.sub h₀).smul _).sub h₁
  have hm (z : Pair) : ‖A z‖ ≤ ‖G‖ := by
    by_cases hz : z ∈ K
    · exact G.norm_coe_le_norm ⟨z,hz⟩
    rw [hA.vanish z (by simpa [K,mem_closedBall] using hz),norm_zero]
    exact norm_nonneg _
  have hu := hA.norm hr hh (norm_nonneg G) hm
  unfold A at hu
  rw [action_sub hh ((hs.sub h₀).smul _) h₁,action_smul hh (hs.sub h₀),
    action_sub hh hs h₀] at hu
  exact hu

#print axioms partial_limited
#print axioms action_derivative
end Helmholtz.P1S4Test
end

/-! Lemma 4.2, C. The Gram operator derivative and a locally
uniform support radius for every member of the moving family. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Moving Helmholtz.P1S4Principal
open scoped InnerProduct ContDiff
namespace Helmholtz.P1S4Test

def gramJet (h : ℝ) (a : ℝ → Pair → ℝ) (t : ℝ) :=
  (action h (partialTime a t))† * action h (a t) +
  (action h (a t))† * action h (partialTime a t)

theorem gram_derivative {R h t : ℝ} {a : ℝ → Pair → ℝ} (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (hr : 0 < R) (hh : 0 < h) (hk : ∀ᶠ s in 𝓝 t, Limited R (a s)) :
    HasDerivAt (fun s => gram (action h (a s))) (gramJet h a t) t := by
  let : StarModule ℝ Op :=
    ⟨fun r A => by
      rw [star_trivial r,← algebraMap_smul ℂ r,← algebraMap_smul ℂ r,star_smul]
      simp⟩
  have hd := action_derivative ha hr hh hk
  simpa only [gram,gramJet,star_eq_adjoint,Pi.mul_def] using! hd.star.mul hd

set_option maxHeartbeats 700000 in
theorem ball_limited (x V : Pair) (τ r b t : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ s in 𝓝 t, Limited R (P1S4Principal.ball x V τ r b g s) := by
  let f := fun s => |P1S4Principal.radius r b τ s| + ‖P1S4Principal.center x V τ s‖
  have hc : Continuous f := by unfold f P1S4Principal.radius P1S4Principal.center; fun_prop
  refine ⟨f t+1,by unfold f; positivity,?_⟩
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds
    (show f t < f t+1 by linarith))] with s hs
  have hprod : ContDiff ℝ ∞ (fun z : Pair => (s,z)) := contDiff_const.prodMk contDiff_id
  have hdiff := (ball_smooth x V τ r b g).comp hprod
  refine ⟨hdiff,?_⟩
  intro z hz
  by_contra he
  have h₁ : lengthSq (z-P1S4Principal.center x V τ s) < |P1S4Principal.radius r b τ s|^2 := by
    rw [sq_abs]
    have hh : 0 < P1S4Principal.argument x V τ r b g s z :=
      lt_of_not_ge fun hu => he (Real.smoothTransition.zero_of_nonpos hu)
    exact argument_pos hg hh
  have h₂ := compact_radius (abs_nonneg _) h₁
  have h₃ : ‖z‖ ≤ f s := (norm_le_norm_sub_add z (P1S4Principal.center x V τ s)).trans (add_le_add h₂.le le_rfl)
  exact hz.not_ge (h₃.trans (show f s < f t+1 from hs).le)

theorem tube_gram {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (x : Pair) (Y : Pair → Pair) (t σ : ℝ) (N i : ℕ) (s : ℝ) :
    HasDerivAt (fun u => gram (action h (tube x Y t d σ N i u)))
      (gramJet h (tube x Y t d σ N i) s) s := by
  have hg := gap_pos (sq_pos_of_pos hd) N
  obtain ⟨R,hr,hk⟩ := ball_limited x (signed t (Y x)) (duration t d)
    (base (d^2) N i) (pace d σ) s hg
  exact gram_derivative (ball_smooth _ _ _ _ _ _) hr hh hk

#print axioms gram_derivative
#print axioms ball_limited
#print axioms tube_gram
end Helmholtz.P1S4Test
end
