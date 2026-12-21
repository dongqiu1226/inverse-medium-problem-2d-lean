import HourBJet

/-! Construct the source cutoff by translating a fixed radial bump.
All derivative costs on the transition band are independent of the pole,
the medium and the frequency. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift (Pair)
open MeasureTheory Set Filter Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 2100000

variable {s : Survey} {d : Transport} {L : ℝ}

def innerBump (d : Transport) : ContDiffBump (0:Plane) :=
  ⟨d.r,2*d.r,d.hr,by linarith [d.hr]⟩
def openBump (d : Transport) (z : Plane) := 1-innerBump d z
def sourceBump (s : Survey) (d : Transport) (t : ℝ) (z : Plane) :=
  openBump d (z-pole s t)

theorem openBump_smooth (d : Transport) : ContDiff ℝ 2 (openBump d) :=
  contDiff_const.sub (innerBump d).contDiff

theorem sourceBump_smooth (s : Survey) (d : Transport) (t : ℝ) :
    ContDiff ℝ 2 (sourceBump s d t) :=
  (openBump_smooth d).comp (contDiff_id.sub contDiff_const)

theorem sourceBump_measurable (s : Survey) (d : Transport) :
    Measurable (fun z : Pair ↦ sourceBump s d z.2 (pole s z.1)) := by
  have hc : Continuous (pole s) := (Incoming.smooth_boundary s.b).continuous
  exact ((openBump_smooth d).continuous.comp
    ((hc.comp continuous_fst).sub (hc.comp continuous_snd))).measurable

theorem sourceBump_inner {x : Plane} {t : ℝ} (hx : ‖x-pole s t‖ < d.r) :
    sourceBump s d t x = 0 := by
  have hh : x-pole s t ∈ closedBall (0:Plane) (innerBump d).rIn := by
    rw [mem_closedBall,dist_zero_right]; exact hx.le
  rw [sourceBump,openBump,(innerBump d).one_of_mem_closedBall hh,sub_self]

theorem sourceBump_outer {x : Plane} {t : ℝ} (hx : 2*d.r ≤ ‖x-pole s t‖) :
    sourceBump s d t x = 1 := by
  have hh : (innerBump d).rOut ≤ dist (x-pole s t) 0 := by
    rw [dist_zero_right]
    exact hx
  rw [sourceBump,openBump,(innerBump d).zero_of_le_dist hh,sub_zero]

theorem sourceBump_bound (s : Survey) (d : Transport) (t : ℝ) (x : Plane) :
    |sourceBump s d t x| ≤ 1 := by
  unfold sourceBump openBump
  rw [abs_of_nonneg (sub_nonneg.mpr (innerBump d).le_one)]
  exact sub_le_self _ ((innerBump d).nonneg' _)

theorem translated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (hf : Differentiable ℝ f) (y : Plane) :
    fderiv ℝ (fun z ↦ f (z-y)) = fun z ↦ fderiv ℝ f (z-y) := by
  funext z
  have h := (hf (z-y)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
  simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using! h.fderiv

private theorem compact_derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {K : Set Plane} (hk : IsCompact K) (hf : Continuous (fderiv ℝ f)) :
    ∃ D : ℝ, ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ D :=
  hk.exists_bound_of_continuousOn hf.continuousOn

theorem sourceBump_cost (s : Survey) (d : Transport) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t x, ‖x-pole s t‖ ≤ 2*d.r →
      |laplace (sourceBump s d t) x| ≤ D ∧ ∀ i, |dirOne (sourceBump s d t) x i| ≤ D := by
  have hf := openBump_smooth d
  have hg : ContDiff ℝ 1 (fderiv ℝ (openBump d)) := hf.fderiv_right (by norm_num)
  have hh : Continuous (fderiv ℝ (fderiv ℝ (openBump d))) := hg.continuous_fderiv (by simp)
  have hk := isCompact_closedBall (0:Plane) (2*d.r)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨D,hD⟩ := compact_derivative_bound (f := fderiv ℝ (openBump d)) hk hh
  refine ⟨max 0 (max C (2*D)),le_max_left _ _,?_⟩
  intro t x hx
  have hx' : x-pole s t ∈ closedBall (0:Plane) (2*d.r) := by rwa [mem_closedBall,dist_zero_right]
  have he : fderiv ℝ (sourceBump s d t) =
      fun z ↦ fderiv ℝ (openBump d) (z-pole s t) :=
    translated (hf.differentiable (by norm_num)) _
  constructor
  · apply le_trans _ ((le_max_right C (2*D)).trans (le_max_right _ _))
    apply laplace_abs
    rw [he,translated (hg.differentiable (by simp))]
    exact hD _ hx'
  intro i
  rw [dirOne,he,← Real.norm_eq_abs]
  have hb : ‖basisVec i‖ = 1 := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
    fin_cases i <;> simp [basisVec]
  refine ((fderiv ℝ (openBump d) (x-pole s t)).le_opNorm _).trans ?_
  rw [hb,mul_one]
  exact (hC _ hx').trans ((le_max_left _ _).trans (le_max_right _ _))

theorem receiver (χ : ContDiffBump (0:Plane)) (hi : L ≤ χ.rIn) (ho : χ.rOut ≤ 7) :
    ReceiverCut χ L := by
  refine ⟨χ.contDiff,?_,?_,?_⟩
  · intro x hx
    exact χ.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact hx.le.trans hi)
  · intro x hx
    exact χ.zero_of_le_dist (by rw [dist_zero_right]; exact ho.trans hx.le)
  intro x
  rw [abs_of_nonneg (χ.nonneg' x)]
  exact χ.le_one

theorem active_band (χ : ContDiffBump (0:Plane)) :
    active χ ⊆ {z | χ.rIn ≤ ‖z‖ ∧ ‖z‖ ≤ χ.rOut} := by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro z hz
  constructor
  · change χ.rIn ≤ ‖z‖
    by_contra! hh
    have he : (χ : ScalarField) =ᶠ[𝓝 z] fun _ ↦ 1 := by
      filter_upwards [(isOpen_lt continuous_norm (continuous_const (y := χ.rIn))).mem_nhds hh] with x hx
      exact χ.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact le_of_lt hx)
    exact hz (by rw [he.fderiv_eq]; simp)
  change ‖z‖ ≤ χ.rOut
  by_contra! hh
  have he : (χ : ScalarField) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt (continuous_const (y := χ.rOut)) continuous_norm).mem_nhds hh] with x hx
    exact χ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hx)
  exact hz (by rw [he.fderiv_eq]; simp)

#print axioms sourceBump_cost
#print axioms active_band
end Helmholtz.Simple.Upper.Defect
end
