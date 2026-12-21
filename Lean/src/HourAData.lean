import HourARecovery
import ScMollifierIntegral

/-!
The compact support used in the continuity argument belongs to
the test, which is only an L² vector. The signed smoothing enters
the low correction through its raw, unfiltered L² representative.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.Concentration.Virial (Coefficient)
open scoped Real

variable {s t : ResolvingRows} {h C D A ε : ℝ} {v : Signal} {n : Plane → ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]

set_option maxHeartbeats 800000 in
theorem field_continuous (hs : positiveRows s) (ht : positiveRows t) (hv : realTest v) :
    ContinuousOn (fieldData s t v) (Ioi 0) := by
  let K := closedBall (0:Plane) 2
  have hk : IsCompact K := isCompact_closedBall _ _
  have hz : ∀ᵐ x : Plane, x ∉ K → v x = 0 := by
    filter_upwards [hv.disk (by norm_num : (5:ℝ)/4 ≤ 2)] with x hx hy
    exact hx (by simpa [K,mem_closedBall] using hy)
  have hi := cutoff_l1 hk v hz
  let F := fun p : Plane × ℝ => angularPair (s p.2 p.1) (t p.2 p.1)
  have hf (p : Plane × ℝ) (hp : 0 < p.2) : ContinuousAt F p :=
    (ordered_cont false).continuousAt.comp (x := p) (f := fun z : Plane × ℝ => (s z.2 z.1,t z.2 z.1)) ((hs p hp).prodMk (ht p hp))
  intro k hk'
  have hp : 0 < k := hk'
  have hI := Icc_mem_nhds (half_lt_self hp) (show k < k+1 by linarith)
  have hpos (j : ℝ) (hj : j ∈ Icc (k/2) (k+1)) := (half_pos hp).trans_le hj.1
  have hc : ContinuousOn F (K ×ˢ Icc (k/2) (k+1)) :=
    fun p h => (hf p (hpos _ h.2)).continuousWithinAt
  obtain ⟨B,hB⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn hc
  apply ContinuousAt.continuousWithinAt
  unfold ContinuousAt fieldData interaction
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hi.norm.mul_const |B|) ?_
  · filter_upwards [hI] with j hj
    have hf' : Continuous (fun x => F (x,j)) :=
      continuous_iff_continuousAt.mpr (fun x =>
        (hf (x,j) (hpos _ hj)).comp (x := x) (f := fun y : Plane => (y,j)) (continuousAt_id.prodMk continuousAt_const))
    exact hi.aestronglyMeasurable.smul hf'.aestronglyMeasurable
  · filter_upwards [hI] with j hj
    filter_upwards [hz] with x hx
    by_cases h : x ∈ K
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hB (x,j) ⟨h,hj⟩).trans (le_abs_self B)) (norm_nonneg _)
    · simp [hx h]
  · filter_upwards with x
    exact tendsto_const_nhds.smul ((hf (x,k) hp).comp (x := k) (f := fun y : ℝ => (x,y)) (continuousAt_const.prodMk continuousAt_id))

def rawCost (D : ℝ) := Real.sqrt (∫ x, diskMajorant (D^2) (3/2) x)

theorem raw_bound (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hh : 0 < h) (hr : radius h ≤ 1/2)
    (hn : Coefficient n D) (he : ∀ x, 1 < ‖x‖ → n x = 1)
    (hv : ∀ᵐ x : Plane, v x = ((smoothAt μ n h x - n x:ℝ):ℂ)) :
    ‖v‖ ≤ rawCost D := by
  have hp : 0 ≤ radius h := by unfold radius; positivity
  have hd := hn.cp
  have hl : (radius h)^2 ≤ 1 := pow_le_one₀ hp (by linarith)
  have hi : ‖v‖^2 ≤ ∫ x, diskMajorant (D^2) (3/2) x := by
    rw [signal_energy]
    refine integral_mono_ae (Lp.memLp v).norm.integrable_sq (Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.disk_integrable _ _) ?_
    filter_upwards [hv] with x hx
    rw [hx,Complex.norm_real,Real.norm_eq_abs]
    change |mollify μ (radius h) n x - n x|^2 ≤ _
    by_cases hx' : ‖x‖ ≤ 3/2
    · rw [diskMajorant,indicator_of_mem (mem_closedBall.mpr (by simpa using hx'))]
      exact pow_le_pow_left₀ (abs_nonneg _) ((mollify_sup hμ hn hp x).trans
        (mul_le_of_le_one_right hd.le hl)) 2
    · rw [diskMajorant,indicator_of_notMem (by simpa [mem_closedBall] using hx'),
        mollify_exterior hμ hp he (by linarith),he x (by linarith)]
      norm_num
  simpa [rawCost] using (Real.sqrt_le_sqrt hi)

theorem filtered_defect (F : FilterChoice (turn*ε))
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hh : 0 < h) (hu : h ≤ 1) (hr : radius h ≤ 1/2)
    (hn : Coefficient n D) (he : ∀ x, 1 < ‖x‖ → n x = 1)
    (hm : Continuous (smoothAt μ n h)) (hc : F.cost D ≤ C) (hA : rawCost D ≤ A) :
    DefectCuts n (smoothAt μ n h) (F.defect μ h n) h C ∧ Continuous (F.defect μ h n) ∧
      ∃ q : Signal, ‖q‖ ≤ A ∧ Recovered F h (F.defect μ h n) q := by
  obtain ⟨hd,hc',_,v,hv,hp⟩ := F.project_defect hμ hh hu hr hn he hm hc
  exact ⟨hd,hc',v,(raw_bound hμ hh hr hn he hv).trans hA,hp⟩

end Helmholtz.Nontrapping.ShellGain.Causal
end
