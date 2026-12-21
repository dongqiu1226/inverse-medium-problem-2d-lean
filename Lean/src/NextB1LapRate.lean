import NextB1WrapRate

/-! The scalar derivative has the correct sign even when the
representative crosses the cut. Extend the mixed derivative by zero
on the geometric diagonal, where the clock itself is nonsmooth. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_continuous)
open Helmholtz.Simple.Rigidity (incidence incidence_open circulation arc_continuity Traces
  time rate_regular rate_last disk_symmetric)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2350000
variable {b s t : ℝ} {n : Medium} {U : Traces}

theorem near_distinct (he : boundaryPoint b s ≠ boundaryPoint b t) :
    ∀ᶠ q : ArcPair in 𝓝 (s,t), boundaryPoint b q.1 ≠ boundaryPoint b q.2 := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he.symm)
  filter_upwards [((arc_continuity b).tendsto (s,t)).eventually (lt_mem_nhds hp)] with q hq
  exact (sub_ne_zero.mp (norm_pos_iff.mp hq)).symm

theorem LapChart.parameter_regular (h : LapChart b n U) (he : boundaryPoint b s ≠ boundaryPoint b t) :
    ContDiffAt ℝ 1 (Function.uncurry (parameter b n)) (s,t) :=
  (rate_regular (h.smooth.germ he)).neg

theorem LapChart.vertical (h : LapChart b n U) (he : boundaryPoint b s ≠ boundaryPoint b t) :
    HasDerivAt (parameter b n s) (deriv (parameter b n s) t) t :=
  rate_last ((h.parameter_regular he).differentiableAt one_ne_zero)

theorem LapChart.nonpos (h : LapChart b n U) (he : boundaryPoint b s ≠ boundaryPoint b t) :
    deriv (parameter b n s) t ≤ 0 := by
  obtain ⟨v,hv,_,hw⟩ := parameter_unwrap (zero_lt_one.trans h.outer) n he
  let A := fun w => v + (w-t)
  have ht : Tendsto A (𝓝 t) (𝓝 v) := by
    simpa [A,Pi.add_def,Pi.sub_def] using ((continuous_const.add (continuous_id.sub continuous_const) :
      Continuous (fun w : ℝ => v+(w-t))).tendsto t)
  have ho := h.lens.reverse_order h.outer (collar _ _) h.smooth s
  have hu : parameter b n s t = incidence b n.n s v := by simpa using hw.eq_of_nhds
  apply le_of_tendsto ((h.vertical he).tendsto_slope.mono_left (nhdsGT_le_nhdsNE t))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds hw,
    mem_nhdsWithin_of_mem_nhds (ht.eventually (isOpen_Ioo.mem_nhds hv))] with w htw he' hv'
  have hw' : v < A w := lt_add_of_pos_right v (sub_pos.mpr htw)
  have hl := ho (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hv') hw'
  rw [slope_def_field,hu,he']
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl.le) (sub_nonneg.mpr htw.le)

theorem LapChart.rate_cont (h : LapChart b n U) : Continuous (Function.uncurry (rate b n)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,t⟩
  by_cases he : boundaryPoint b s = boundaryPoint b t
  · exact rate_touch h.outer n he
  have hf : ContinuousAt (fderiv ℝ (Function.uncurry (parameter b n))) (s,t) :=
    ((h.parameter_regular he).fderiv_right (m:=0) (by norm_num)).continuousAt
  have hc := (hf.clm_apply (continuousAt_const (y:=((0,1):ArcPair)))).neg
  apply hc.congr_of_eventuallyEq
  filter_upwards [near_distinct he] with q hq
  change rate b n q.1 q.2 = _
  rw [rate,if_neg hq]
  exact congrArg Neg.neg (((h.parameter_regular hq).differentiableAt one_ne_zero).hasFDerivAt
    |>.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))).deriv

theorem LapChart.incoming (h : LapChart b n U) :
    OpticalComparison.Incoming b (time b n.n) (rate b n) := by
  refine ⟨h.rate_cont,?_,?_,?_⟩
  · intro s t
    rw [rate]
    split_ifs with he
    · exact le_rfl
    exact neg_nonneg.mpr (h.nonpos he)
  · intro s t he
    rw [arc_point,arc_point] at he
    exact if_pos he
  intro s t he
  rw [arc_point,arc_point] at he
  have hd := rate_last ((h.smooth t s he.symm).differentiableAt (by norm_num))
  refine ⟨hd.differentiableAt,?_⟩
  have hfun : (fun u => deriv (time b n.n u) s) = fun u => -parameter b n s u := by
    funext u
    rw [parameter,neg_neg,Rigidity.entryRate,
      show time b n.n u = fun w => time b n.n w u from funext fun _ => disk_symmetric _ _ _ _]
  rw [hfun,rate,if_neg he]
  exact (h.vertical he).neg

#print axioms LapChart.incoming
end Helmholtz.Simple.Upper.Incoming.Boundary
end
