import NextB3Positive

/-! Build the angular arclength substitution on the entire real lift.
A positive speed suffices. Absolute angles and cuts never enter the
definition of the inverse map. The inverse derivative uses three,
and only three, derivatives of the original angular speed. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Topology Real ContDiff
set_option maxHeartbeats 1700000

variable {f g : ℝ → ℝ} {a A B t x y : ℝ} {n : ℕ} {U : ArcParam}

def sweep (f : ℝ → ℝ) (t x : ℝ) := ∫ u in t..x+t, f u

theorem sweep_d (hf : Continuous f) (t x : ℝ) :
    HasDerivAt (sweep f t) (f (x+t)) x := by
  have hd : HasDerivAt (fun z => ∫ u in t..z, f u) (f (x+t)) (x+t) :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  simpa only [sweep,Function.comp_def,mul_one] using! hd.comp x ((hasDerivAt_id' x).add_const t)

theorem sweep_zero (f : ℝ → ℝ) (t : ℝ) : sweep f t 0 = 0 := by simp [sweep]

theorem sweep_gap (hf : Continuous f) (hl : ∀ z, a ≤ f z) (t : ℝ) (hxy : x < y) :
    a*(y-x) ≤ sweep f t y-sweep f t x := by
  obtain ⟨z,_,he⟩ := exists_deriv_eq_slope (sweep f t) hxy
    (fun z _ => (sweep_d hf t z).continuousAt.continuousWithinAt)
    (fun z _ => (sweep_d hf t z).differentiableAt.differentiableWithinAt)
  rw [(sweep_d hf t z).deriv] at he
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp ((hl _).trans_eq he)

theorem sweep_mono (ha : 0 < a) (hf : Continuous f) (hl : ∀ z, a ≤ f z)
    (t : ℝ) : StrictMono (sweep f t) :=
  fun _ _ h => sub_pos.mp ((mul_pos ha (sub_pos.mpr h)).trans_le (sweep_gap hf hl t h))

theorem sweep_onto (ha : 0 < a) (hf : Continuous f) (hl : ∀ z, a ≤ f z)
    (t : ℝ) : Function.Surjective (sweep f t) := by
  intro z
  let r := (|z|+1)/a
  have hr : 0 < r := by unfold r; positivity
  have h₁ := sweep_gap hf hl t (neg_lt_zero.mpr hr)
  have h₂ := sweep_gap hf hl t hr
  rw [sweep_zero] at h₁ h₂
  have he : a*r = |z|+1 := mul_div_cancel₀ _ ha.ne'
  have hz : z ∈ Icc (sweep f t (-r)) (sweep f t r) :=
    ⟨by linarith [neg_abs_le z],by linarith [le_abs_self z]⟩
  obtain ⟨w,_,hw⟩ := intermediate_value_Icc (show -r ≤ r by linarith)
    (show ContinuousOn (sweep f t) _ from
      fun x _ => (sweep_d hf t x).continuousAt.continuousWithinAt) hz
  exact ⟨w,hw⟩

theorem lift_cont (ha : 0 < a) (hf : Continuous f) (hl : ∀ z, a ≤ f z)
    (he : ∀ z, sweep f t (g z) = z) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨a*ε,mul_pos ha hε,?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  apply lt_of_mul_lt_mul_left _ ha.le
  rcases lt_trichotomy (g x) (g y) with h|h|h
  · have hh := sweep_gap hf hl t h
    rw [he,he] at hh
    rw [abs_of_pos (sub_pos.mpr h)]
    exact hh.trans_lt ((le_abs_self _).trans_lt hy)
  · rw [h,sub_self,abs_zero,mul_zero]
    exact mul_pos ha hε
  have hh := sweep_gap hf hl t h
  rw [he,he] at hh
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
  rw [abs_sub_comm] at hy
  exact hh.trans_lt ((le_abs_self _).trans_lt hy)

theorem lift_d (ha : 0 < a) (hf : Continuous f) (hl : ∀ z, a ≤ f z)
    (he : ∀ z, sweep f t (g z) = z) (x : ℝ) :
    HasDerivAt g (f (g x+t))⁻¹ x := by
  have ht : Tendsto g (𝓝[≠] x) (𝓝[≠] (g x)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(lift_cont ha hf hl he).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    have hn : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
    filter_upwards [hn] with y hy
    exact fun h => hy ((he y).symm.trans ((congrArg (sweep f t) h).trans (he x)))
  have hd := ((hasDerivAt_iff_tendsto_slope.mp (sweep_d hf t (g x))).comp ht).inv₀
    (ha.trans_le (hl _)).ne'
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine hd.congr' (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply,slope_def_field,he,inv_div]

def liftCost (B : ℝ) : ℕ → ℝ
  | 0 => B
  | j+1 => composeCost B (liftCost B j) (j+1)

theorem lift_ctrl (h : Controlled n B g) (he : U.w = pullback U g t) :
    Controlled n (liftCost B n) U.w := by
  induction n with
  | zero =>
    rw [Controlled,liftCost]
    exact ⟨U.speed,fun x => by rw [he]; exact h.value _⟩
  | succ n ih =>
    have hd := ctrl_pull h (ih h.down) t
    rw [← he] at hd
    exact hd

theorem lifted (ha : 0 < a) (h : Controlled 3 A f) (hl : ∀ z, a ≤ f z) (t : ℝ) :
    ∃ U : ArcParam, Controlled 3 (liftCost (inverseCap a A 3) 3) U.w ∧
      (∀ z, A⁻¹ ≤ U.w z) ∧ (∀ z, U.w z * f (U.t z+t) = 1) := by
  choose g hg using sweep_onto ha h.cont hl t
  have hp (z : ℝ) := ha.trans_le (hl z)
  let U : ArcParam := ⟨g,fun z => (f (g z+t))⁻¹,
    (sweep_mono ha h.cont hl t).injective ((hg 0).trans (sweep_zero _ _).symm),
    lift_d ha h.cont hl hg,
    (h.cont.comp ((lift_cont ha h.cont hl hg).add continuous_const)).inv₀ (fun z => (hp _).ne'),
    inv_pos.mpr (hp _)⟩
  refine ⟨U,lift_ctrl (t:=t) (inverse_ctrl ha h hl) rfl,?_,fun z =>
    inv_mul_cancel₀ (hp (g z+t)).ne'⟩
  intro z
  have hu : f (g z+t) ≤ A := (le_abs_self _).trans (h.value _)
  simpa only [one_div] using one_div_le_one_div_of_le (hp _) hu

#print axioms lifted
end Helmholtz.Simple.Upper.Adaptive
end
