import HourDMoving

/-! Continuity on the open positive axis with values in operator norm. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Real Topology ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison Helmholtz.Direct.Acoustic
open Helmholtz.WaveWindow.Control
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_norm ball_ae volumeFactor)
open Helmholtz.Paper.SmoothRows (anglesOf planeWaves angular_pairing evalRow)
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (projection)
namespace Helmholtz.HourD

variable {H : Profile} {S k : ℝ}

theorem green_functionals (c : ClassicalFacts H) (hS : 0 < S) :
    ∃ T : Plane × ℝ → Space →L[ℂ] ℂ,
      (∀ q : Plane × ℝ, 0 < q.2 → ContinuousAt T q) ∧
      ∀ q : Plane × ℝ, 0 < q.2 → ∀ f, T q f = freeImage H S q.2 f q.1 := by
  have he (s : ℝ) : ∃ A : Plane → Space →L[ℂ] ℂ, 0 < s → ∀ x f,
      A x f = freeImage H S s f x := by
    by_cases hs : 0 < s
    · obtain ⟨A,ha⟩ := green_evaluation c.nicholson c.relations hS hs
      refine ⟨fun x => (s:ℂ)^2 • A x,fun _ x f => ?_⟩
      rw [ContinuousLinearMap.smul_apply,smul_eq_mul,ha,free_image_eq]
    exact ⟨0,fun h => (hs h).elim⟩
  choose A ha using he
  let T (q : Plane × ℝ) := A q.2 q.1
  refine ⟨T,?_,fun q hq f => ha _ hq _ _⟩
  intro q hq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh := moving_row c.nicholson c.relations hS q hq
  filter_upwards [continuousAt_snd.eventually (Ioi_mem_nhds hq),
    hh.eventually (Iio_mem_nhds (sq_pos_of_pos (half_pos hε)))] with z hz h
  change 0 < z.2 at hz
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le ?_)
    (half_lt_self hε)
  intro f
  let K (p : Plane × ℝ) (y : Plane) := freqKernel H p.2 (p.1,y)
  have hm (p : Plane × ℝ) (hp : 0 < p.2) : Measurable (K p) :=
    (freqKernel_meas c.relations hp).comp (measurable_const.prodMk measurable_id)
  have hi (p : Plane × ℝ) (hp : 0 < p.2) :=
    row_square c.nicholson c.relations hS hp p.1
  have hj : Integrable (fun y => ‖K z y-K q y‖^2) (volDisk S) := by
    refine (((hi z hz).add (hi q hq)).const_mul 2).mono'
      (((hm z hz).sub (hm q hq)).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change _ ≤ 2*(‖K z y‖^2+‖K q y‖^2)
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖K z y‖-‖K q y‖)]
  have hbound := (disk_apply ((hm z hz).sub (hm q hq)) hj f).2
  have hsmall : (∫ y, ‖K z y-K q y‖^2 ∂volDisk S) < (ε/2)^2 := by
    rw [volDisk,← integral_indicator (show MeasurableSet (ball S) from measurableSet_ball)]
    exact h
  rw [ContinuousLinearMap.sub_apply,show T z f = _ from ha _ hz _ f,
    show T q f = _ from ha _ hq _ f,freeImage,freeImage,
    ← integral_sub (disk_apply (hm z hz) (hi z hz) f).1 (disk_apply (hm q hq) (hi q hq) f).1]
  simp_rw [← sub_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact hbound.trans (mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg _))

theorem incident_functionals :
    ∃ E : Plane × ℝ → CircleL2 →L[ℂ] ℂ, Continuous E ∧
      ∀ q g, E q g = planeWaves q.2 g q.1 := by
  letI : IsFiniteMeasure ν := Direct.Comparison.finite_arc
  choose r hr using incident_vectors
  let u (p : Plane × ℝ) := r p.2 p.1
  have hu : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hi : Tendsto (fun p : Plane × ℝ =>
        ∫ θ, ‖inc p.2 θ p.1-inc q.2 θ q.1‖^2 ∂ν)
        (𝓝 q) (𝓝 (∫ _θ, (0:ℝ) ∂ν)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => (4:ℝ))
      · filter_upwards with p
        exact ((((incident_joint p.2).comp (continuous_const.prodMk continuous_id)).sub
          ((incident_joint q.2).comp (continuous_const.prodMk continuous_id))).norm.pow 2).aestronglyMeasurable
      · filter_upwards with p
        filter_upwards with θ
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
        rw [inc_unit,inc_unit]
        norm_num
      · exact integrable_const _
      · filter_upwards with θ
        have ht : Continuous (fun p : Plane × ℝ => ‖inc p.2 θ p.1-inc q.2 θ q.1‖^2) := by
          unfold inc turn projection
          fun_prop
        simpa using ht.tendsto q
    rw [integral_zero] at hi
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hi.eventually (Iio_mem_nhds (sq_pos_of_pos he))] with p hp
    rw [dist_eq_norm]
    have hsq : ‖u p-u q‖^2 < ε^2 := by
      rw [← angle_energy]
      apply lt_of_eq_of_lt _ hp
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (u p) (u q),(hr p.2 p.1).1,(hr q.2 q.1).1] with θ hx hy hz
      rw [hx,Pi.sub_apply,show u p θ = _ from hy,show u q θ = _ from hz,← map_sub,
        Complex.norm_conj]
      rfl
    nlinarith
  let z := ((2*π:ℝ):ℂ)⁻¹
  refine ⟨fun p => z • toDual ℂ CircleL2 (u p),
    (continuous_const (y := z)).smul ((toDual ℂ CircleL2).continuous.comp hu),?_⟩
  intro p g
  change z*inner ℂ (u p) g = _
  rw [← incoming_eq,angular_pairing (hr p.2 p.1).1,evalRow,div_eq_mul_inv,mul_comm]

theorem free_family (S : ℝ) :
    ∃ W : ℝ → Synthesis, (∀ s, 0 < s → FreeSynthesis (W s) s S) ∧
      ∀ k, 0 < k → ContinuousAt W k := by
  have he (s : ℝ) : ∃ W : Synthesis, 0 < s → FreeSynthesis W s S := by
    by_cases hs : 0 < s
    · obtain ⟨W,hW⟩ := free_synthesis hs S
      exact ⟨W,fun _ => hW⟩
    exact ⟨0,fun h => (hs h).elim⟩
  choose W hw using he
  obtain ⟨E,hc,hE⟩ := incident_functionals
  refine ⟨W,hw,?_⟩
  intro k hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hv : 0 ≤ volumeFactor S := norm_nonneg _
  let e := ε / (volumeFactor S + 1)
  have ep : 0 < e := by unfold e; positivity
  have hs := (isCompact_closedBall (0:Plane) S).prod
    (isCompact_closedBall k 1)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hc.continuousOn) e ep
  filter_upwards [Metric.ball_mem_nhds k hδ,Metric.closedBall_mem_nhds k zero_lt_one,
    Ioi_mem_nhds hk] with s hs' hs₁ hs₂
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg ep.le hv) ?_) ?_
  · intro g
    let f := planeWaves s g - planeWaves k g
    have hf : Continuous f := (herglotz _ hs₂ g).1.sub (herglotz _ hk g).1
    have hg : (W s-W k) g = onBall S f hf := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (W s g) (W k g),hw s hs₂ g,hw k hk g,
        ball_ae S f hf] with x hx hy hz ht
      rw [ContinuousLinearMap.sub_apply,hx,Pi.sub_apply,hy,hz,ht]
      by_cases h : x ∈ ball S <;> simp [h,f]
    rw [hg,mul_right_comm]
    apply ball_norm hf (by positivity)
    intro x hx
    have hx' : x ∈ Metric.closedBall (0:Plane) S := Metric.ball_subset_closedBall hx
    have hu := hd (x,s) ⟨hx',hs₁⟩ (x,k) ⟨hx',Metric.mem_closedBall_self zero_le_one⟩
      (by rw [Prod.dist_eq,dist_self]; exact max_lt hδ (Metric.mem_ball.mp hs') )
    change ‖planeWaves s g x - planeWaves k g x‖ ≤ _
    rw [← hE (x,s),← hE (x,k),← ContinuousLinearMap.sub_apply]
    rw [dist_eq_norm] at hu
    exact ((E (x,s)-E (x,k)).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _))
  · unfold e
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

#print axioms green_functionals
#print axioms incident_functionals
#print axioms free_family
end Helmholtz.HourD
end
