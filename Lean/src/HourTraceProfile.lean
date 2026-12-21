import HourTraceRows

/- Keep the disk fixed as the energy and the base point vary.
Restricted volume gives domination even on the sharp boundary. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set MeasureTheory Filter Metric
open scoped Real Topology ContDiff ComplexConjugate InnerProduct
open Helmholtz.HourD (PhysicalCuts Operators)
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Paper.SmoothRows (rightRow weighted left)
open Helmholtz.Radial.Circle (CircleL2)
variable {h S : ℝ} {B : Symbol} {m : Plane → ℝ} {G : Set (Plane → ℝ)} {D : Operators}

theorem integral_local {p : Plane × ℝ} {U : Set (Plane × ℝ)} (ho : IsOpen U) (hp : p ∈ U)
    (F : (Plane × ℝ) → Plane → CircleL2)
    (hc : ∀ q ∈ U, ∀ y, ContinuousAt (Function.uncurry F) (q,y)) (S : ℝ) :
    ContinuousAt (fun q => ∫ y in ball (0:Plane) S, F q y) p := by
  obtain ⟨r,hr,hs⟩ := isOpen_iff.mp ho p hp
  have hb : closedBall p (r/2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hs
  have h₀ : closedBall p (r/2) ∈ 𝓝 p := closedBall_mem_nhds _ (half_pos hr)
  have hcont : ContinuousOn (Function.uncurry F)
      (closedBall p (r/2) ×ˢ closedBall (0:Plane) S) :=
    fun q hq => (hc _ (hb hq.1) q.2).continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall p (r/2)).prod
    (isCompact_closedBall (0:Plane) S)).exists_bound_of_continuousOn hcont
  have hi : IntegrableOn (fun _ : Plane => M) (ball (0:Plane) S) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  unfold ContinuousAt
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [h₀] with q hq
    have hf : Continuous (F q) := continuous_iff_continuousAt.mpr fun y =>
      (hc q (hb hq) y).comp (continuousAt_const.prodMk continuousAt_id)
    exact hf.aestronglyMeasurable
  · filter_upwards [h₀] with q hq
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hM (q,y) ⟨hq,ball_subset_closedBall hy⟩
  filter_upwards with y
  exact (hc p hp y).comp (x := p) (f := fun q => (q,y)) (continuousAt_id.prodMk continuousAt_const)

set_option maxHeartbeats 800000 in
theorem observed_positive (hd : PhysicalCuts D G S) (hg : m ∈ G)
    (w : Weights m) (hb : Pure B) (hh : 0 < h) (hm : Continuous m)
    (hu : positiveRows (D.r m)) :
    positiveRows (observed w h (D.V m) S B) := by
  let U := {q : Plane × ℝ | 0 < q.2}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_snd
  let F := fun q : Plane × ℝ =>
    rightRow h (fun _ _ => 1) (Function.uncurry B)
      (weighted m (D.r m (Real.sqrt q.2/h))) q.1
  have hl := left_continuous hb.smooth hb.compact
    (κ:=fun _ _ => 1) continuous_const hh
  have hc (q : Plane × ℝ) (hq : q ∈ U) (y : Plane) :
      ContinuousAt (Function.uncurry F) (q,y) := by
    have h₁ : Continuous (fun z : (Plane × ℝ) × Plane => (z.2,Real.sqrt z.1.2/h)) := by fun_prop
    have h₂ : Continuous (fun z : (Plane × ℝ) × Plane =>
        left h (fun _ _ => 1) (Function.uncurry B) z.1.1 z.2) :=
      by
        have hp : Continuous (fun z : (Plane × ℝ) × Plane => (z.1.1,z.2)) :=
          continuous_fst.fst.prodMk continuous_snd
        simpa only [Function.comp_def,Function.uncurry] using! hl.comp hp
    have he := hu (y,Real.sqrt q.2/h) (div_pos (Real.sqrt_pos.mpr hq) hh)
    exact (Complex.continuous_conj.comp h₂).continuousAt.smul
      ((hm.comp continuous_snd).sqrt.continuousAt.smul (he.comp (x := (q,y)) (f := fun z : (Plane × ℝ) × Plane => (z.2,Real.sqrt z.1.2/h)) h₁.continuousAt))
  intro p hp
  apply (integral_local ho hp F hc S).congr
  filter_upwards [ho.mem_nhds (show p ∈ U from hp)] with q hq
  exact (trace_identity hd hg w hb hh hm hu hq q.1).symm

set_option maxHeartbeats 800000 in
theorem observed_profile {χ : ℝ → ℝ} (H : P1S4Profile.Profile χ) {u v : ResolvingRows}
    (hu : positiveRows u) (hv : positiveRows v) :
    Continuous (bandProfile χ (u,v)) := by
  refine profile_on_positive H.smooth.continuous ?_ hu hv
  intro E he
  have hz : E ∉ tsupport χ := fun ht => he.not_gt (H.positive ht)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
    (show E ∈ (tsupport χ)ᶜ from hz)] with t ht
  exact image_eq_zero_of_notMem_tsupport ht
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
