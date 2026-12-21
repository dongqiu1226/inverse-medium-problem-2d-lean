import WFB2NoReturn

/-! Every solution from outside the unit disk can be obtained from
a solution launched on the unit circle, or from a free line when no
contact occurs. Thus global existence on the enlarged disk does
not require an additional ODE existence theorem. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.P1S5Prior Helmholtz.Convexity
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1600000
variable {n : Medium} {x v : Plane}

theorem field_closed_exterior (hn : ContDiff ℝ 2 n.n) (hx : 1 ≤ ‖x‖) (v : Plane) :
    geodesicField n (x,v) = (v,0) := by
  have hc : Continuous (fun t : ℝ => geodesicField n (t • x,v)) :=
    (field_c1 hn).continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
  have ht : Tendsto (fun t : ℝ => geodesicField n (t • x,v)) (𝓝[>] 1)
      (𝓝 (geodesicField n (x,v))) := by
    simpa only [one_smul] using (hc.continuousWithinAt (s:=Ioi (1:ℝ)) (x:=1)).tendsto
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 1 < t at ht
  have h : 1 < ‖t • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans ht)]
    exact ht.trans_le (le_mul_of_one_le_right (zero_lt_one.trans ht).le hx)
  simp [geodesicField,exterior_acceleration n h]

theorem first_free_contact {g : ℝ → ℝ} (hg : Continuous g)
    (h₀ : 1 < g 0) (hh : ∃ t, g t ≤ 1) :
    ∃ u, g u = 1 ∧ ∀ s ∈ uIcc 0 u, 1 ≤ g s := by
  obtain ⟨t,ht⟩ := hh
  let Z := {s | g s = 1}
  have hc : IsClosed Z := isClosed_eq hg continuous_const
  rcases le_total 0 t with h|h
  · obtain ⟨v,hv,he⟩ := intermediate_value_Icc' h hg.continuousOn
      (show (1:ℝ) ∈ Icc _ _ from ⟨ht,h₀.le⟩)
    obtain ⟨u,⟨hu,hu'⟩,hmin⟩ := (isCompact_Icc.inter_right hc).exists_isLeast
      (show (Icc 0 t ∩ Z).Nonempty from ⟨v,hv,he⟩)
    change g u = 1 at hu'
    refine ⟨u,hu',?_⟩
    rw [uIcc_of_le hu.1]
    intro s hs
    by_contra! hs'
    obtain ⟨p,hp,hp'⟩ := intermediate_value_Icc' hs.1 hg.continuousOn
      (show (1:ℝ) ∈ Icc _ _ from ⟨hs'.le,h₀.le⟩)
    have hup : u ≤ p := hmin ⟨⟨hp.1,hp.2.trans (hs.2.trans hu.2)⟩,hp'⟩
    rw [le_antisymm hs.2 (hup.trans hp.2),hu'] at hs'
    exact lt_irrefl _ hs'
  · obtain ⟨v,hv,he⟩ := intermediate_value_Icc h hg.continuousOn
      (show (1:ℝ) ∈ Icc _ _ from ⟨ht,h₀.le⟩)
    obtain ⟨u,⟨hu,hu'⟩,hmax⟩ := (isCompact_Icc.inter_right hc).exists_isGreatest
      (show (Icc t 0 ∩ Z).Nonempty from ⟨v,hv,he⟩)
    change g u = 1 at hu'
    refine ⟨u,hu',?_⟩
    rw [uIcc_of_ge hu.2]
    intro s hs
    by_contra! hs'
    obtain ⟨p,hp,hp'⟩ := intermediate_value_Icc hs.2 hg.continuousOn
      (show (1:ℝ) ∈ Icc _ _ from ⟨hs'.le,h₀.le⟩)
    have hpu : p ≤ u := hmax ⟨⟨(hu.1.trans hs.1).trans hp.1,hp.2⟩,hp'⟩
    rw [le_antisymm (hp.1.trans hpu) hs.1,hu'] at hs'
    exact lt_irrefl _ hs'

theorem match_contact (hn : ContDiff ℝ 2 n.n) {f g : ℝ → PhaseState} {u : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ t ∈ uIcc 0 u, HasDerivAt f (geodesicField n (f t)) t)
    (hg' : ∀ t ∈ uIcc 0 u, HasDerivAt g (geodesicField n (g t)) t)
    (he : f u = g u) : f 0 = g 0 := by
  obtain ⟨M,hM⟩ := (isCompact_uIcc (a:=0) (b:=u)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨N,hN⟩ := (isCompact_uIcc (a:=0) (b:=u)).exists_bound_of_continuousOn hg.continuousOn
  let K := closedBall (0:PhaseState) (max M N)
  obtain ⟨L,hL⟩ := (field_c1 hn).contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0:PhaseState) (max M N)) (isCompact_closedBall _ _)
  have hfK (t : ℝ) (h : t ∈ uIcc 0 u) : f t ∈ K :=
    mem_closedBall_zero_iff.mpr ((hM t h).trans (le_max_left _ _))
  have hgK (t : ℝ) (h : t ∈ uIcc 0 u) : g t ∈ K :=
    mem_closedBall_zero_iff.mpr ((hN t h).trans (le_max_right _ _))
  rcases le_total 0 u with h|h
  · rw [uIcc_of_le h] at hf' hg' hfK hgK
    exact ODE_solution_unique_of_mem_Icc_left (a:=0) (b:=u)
      (v:=fun _ => geodesicField n) (s:=fun _ => K) (fun _ _ => hL)
      hf.continuousOn (fun t ht => (hf' t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => hfK t (Ioc_subset_Icc_self ht))
      hg.continuousOn (fun t ht => (hg' t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => hgK t (Ioc_subset_Icc_self ht)) he (left_mem_Icc.mpr h)
  · rw [uIcc_of_ge h] at hf' hg' hfK hgK
    exact ODE_solution_unique_of_mem_Icc_right (a:=u) (b:=0)
      (v:=fun _ => geodesicField n) (s:=fun _ => K) (fun _ _ => hL)
      hf.continuousOn (fun t ht => (hf' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => hfK t (Ico_subset_Icc_self ht))
      hg.continuousOn (fun t ht => (hg' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => hgK t (Ico_subset_Icc_self ht)) he (right_mem_Icc.mpr h)

theorem global_optical_solution (hs : SimpleDisc n 1) (x v : Plane) :
    ∃ z : ℝ → PhaseState, solution n x v z := by
  rcases le_or_gt ‖x‖ 1 with hx|hx
  · obtain ⟨f,_,hf,_⟩ := hs.2.2 x (mem_closedBall_zero_iff.mpr hx)
    exact ⟨f v,(hf v).1⟩
  let g : ℝ → PhaseState := fun t => (x + t • v,v)
  have hg (t : ℝ) : HasDerivAt g (v,0) t := by
    simpa [g] using (((hasDerivAt_id' t).smul_const v).const_add x).prodMk (hasDerivAt_const t v)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hG (t : ℝ) (ht : 1 ≤ ‖(g t).1‖) : HasDerivAt g (geodesicField n (g t)) t := by
    rw [show geodesicField n (g t) = (v,0) from field_closed_exterior hs.2.1 ht v]
    exact hg t
  by_cases hh : ∃ t, ‖(g t).1‖ ≤ 1
  · obtain ⟨u,hu,hout⟩ := first_free_contact hc.fst.norm (by simpa [g] using hx) hh
    obtain ⟨Z,_,hZ,_⟩ := hs.2.2 (g u).1 (mem_closedBall_zero_iff.mpr hu.le)
    let f := fun t => Z v (t-u)
    have hf (t : ℝ) : HasDerivAt f (geodesicField n (f t)) t := by
      simpa only [f,Function.comp_def,one_smul,geodesicField] using!
        ((hZ v).1.2 (t-u)).scomp t ((hasDerivAt_id' t).sub_const u)
    have he : f u = g u := by simp only [f,sub_self,(hZ v).1.1]; rfl
    have hmatch := match_contact hs.2.1
      (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)) hc
      (fun t _ => hf t) (fun t ht => hG t (hout t ht)) he
    exact ⟨f,hmatch.trans (by simp [g]),hf⟩
  exact ⟨g,by simp [g],fun t => hG t (le_of_not_ge (fun h => hh ⟨t,h⟩))⟩

#print axioms field_closed_exterior
#print axioms first_free_contact
#print axioms match_contact
#print axioms global_optical_solution
end Helmholtz.Interfaces.RayForms
end
