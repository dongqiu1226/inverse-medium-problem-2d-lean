import PicardWeights

/- Take the limit on the whole real line. The same iterates handle
both signs of time. No compactness assumption on the initial data. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem iterate_tail {F : E → E} {K : ℝ} (hF : Continuous F)
    (hK : 1 ≤ K) (hL : ∀ x y, ‖F x-F y‖ ≤ (K/2)*‖x-y‖)
    (a : E) {i j : ℕ} (hij : i ≤ j) (t : ℝ) :
    ‖iterate F a j t - iterate F a i t‖ ≤
      (2*((1/2:ℝ)^i - (1/2:ℝ)^j)*‖F a‖)*Real.exp (K*|t|) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have he : iterate F a (j+1) t - iterate F a i t =
        iterate F a (j+1) t - iterate F a j t + (iterate F a j t - iterate F a i t) := by abel
    rw [he]
    apply (norm_add_le _ _).trans
    apply (add_le_add (iterate_incr hF hK hL a j t) ih).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem picard_zero (B : ℝ) :
    Tendsto (fun i : ℕ => (1/2:ℝ)^i*B) atTop (𝓝 0) := by
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).mul_const B

theorem picard_cauchy {F : E → E} {K : ℝ} (hF : Continuous F)
    (hK : 1 ≤ K) (hL : ∀ x y, ‖F x-F y‖ ≤ (K/2)*‖x-y‖)
    (a : E) (t : ℝ) : CauchySeq (fun j => iterate F a j t) := by
  let B := 2 * ‖F a‖ * Real.exp (K*|t|)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((picard_zero B).eventually (gt_mem_nhds hε))
  have hb (i j : ℕ) (hi : N ≤ i) (hj : i ≤ j) :
      dist (iterate F a i t) (iterate F a j t) < ε := by
    rw [dist_comm,dist_eq_norm]
    apply lt_of_le_of_lt (iterate_tail hF hK hL a hj t)
    apply lt_of_le_of_lt _ (hN i hi)
    unfold B
    linarith [show 0 ≤ (1/2:ℝ)^j * ‖F a‖ * Real.exp (K*|t|) by positivity]
  refine ⟨N,?_⟩
  intro i hi j hj
  rcases le_total i j with hij|hij
  · exact hb i j hi hij
  · rw [dist_comm]
    exact hb j i hj hij

theorem picard_error {F : E → E} {K : ℝ} (hF : Continuous F)
    (hK : 1 ≤ K) (hL : ∀ x y, ‖F x-F y‖ ≤ (K/2)*‖x-y‖)
    {a : E} {X : ℝ → E} (h : ∀ t, Tendsto (fun i => iterate F a i t) atTop (𝓝 (X t)))
    (i : ℕ) (t : ℝ) :
    ‖iterate F a i t - X t‖ ≤ 2*(1/2:ℝ)^i*‖F a‖*Real.exp (K*|t|) := by
  rw [norm_sub_rev]
  apply le_of_tendsto ((h t).sub_const (iterate F a i t)).norm
  filter_upwards [eventually_ge_atTop i] with j hj
  apply (iterate_tail hF hK hL a hj t).trans
  linarith [show 0 ≤ (1/2:ℝ)^j * ‖F a‖ * Real.exp (K*|t|) by positivity]

theorem picard_cont {F : E → E} {K : ℝ} (hF : Continuous F)
    (hK : 1 ≤ K) (hL : ∀ x y, ‖F x-F y‖ ≤ (K/2)*‖x-y‖)
    {a : E} {X : ℝ → E} (h : ∀ t, Tendsto (fun i => iterate F a i t) atTop (𝓝 (X t))) :
    Continuous X := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let B := 2 * ‖F a‖ * Real.exp (K*(|t|+1))
  obtain ⟨i,hi⟩ := ((picard_zero B).eventually (gt_mem_nhds
    (by positivity : 0 < ε/3))).exists
  have hnear (s : ℝ) (hs : dist s t < 1) : dist (iterate F a i s) (X s) < ε/3 := by
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (picard_error hF hK hL h i s)
    apply lt_of_le_of_lt _ hi
    have ha := norm_sub_norm_le s t
    rw [← dist_eq_norm,Real.norm_eq_abs,Real.norm_eq_abs] at ha
    have hv := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (show |s| ≤ |t|+1 by linarith) (zero_le_one.trans hK))
    exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*(1/2:ℝ)^i*‖F a‖)).trans_eq
      (by unfold B; ring)
  have hct : ContinuousAt (iterate F a i) t := (iterate_cont hF a i).continuousAt
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hct (ε/3) (by positivity)
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro s hs
  have ha := hd (lt_min_iff.mp hs).1
  have hb := hnear s (lt_min_iff.mp hs).2
  have hc := hnear t (by simp)
  have hp := dist_triangle (X s) (iterate F a i s) (X t)
  rw [dist_comm (X s) (iterate F a i s)] at hp
  linarith [dist_triangle (iterate F a i s) (iterate F a i t) (X t)]

/-- Global existence with no outside selection of trajectories or
existence interval. No uniqueness theorem is needed to take this limit. -/
theorem global_solution {F : E → E} {K : ℝ} (hF : Continuous F)
    (hK : 1 ≤ K) (hL : ∀ x y, ‖F x-F y‖ ≤ (K/2)*‖x-y‖)
    (a : E) : ∃ X : ℝ → E, X 0 = a ∧ ∀ t, HasDerivAt X (F (X t)) t := by
  choose X hX using fun t => cauchySeq_tendsto_of_complete (picard_cauchy hF hK hL a t)
  have hc := picard_cont hF hK hL hX
  have he : X = step F a X := by
    funext t
    have hu : Tendsto (fun j : ℕ => iterate F a (j+1) t) atTop (𝓝 (X t)) :=
      (hX t).comp (tendsto_add_atTop_nat 1)
    have hb : ‖X t-step F a X t‖ ≤ 0 := by
      apply le_of_tendsto_of_tendsto (hu.sub_const (step F a X t)).norm
        (picard_zero (‖F a‖*Real.exp (K*|t|)))
      filter_upwards with j
      have h := step_bound hF (iterate_cont hF a j) hc
        (by positivity : 0 ≤ 2*(1/2:ℝ)^j*‖F a‖) hL a t
        (fun s _ => picard_error hF hK hL hX j s) (zero_le_one.trans hK)
      exact h.trans_eq (by ring)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  refine ⟨X,?_,?_⟩
  · exact (congrFun he 0).trans (by simp [step])
  · intro t
    have hd := step_deriv hF hc a t
    rwa [← he] at hd

#print axioms iterate_tail
#print axioms picard_zero
#print axioms picard_cauchy
#print axioms picard_error
#print axioms picard_cont
#print axioms global_solution
end Helmholtz.Flow
end
