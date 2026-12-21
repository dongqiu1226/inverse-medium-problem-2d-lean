import NextB1Exit

/-! Local unwrapping of the terminal arclength. This also calculates
the vanishing order of the mixed density on the geometric diagonal,
including all translates of that diagonal by a whole lap. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_continuous)
open Helmholtz.Simple.Rigidity (incidence incidence_open circulation circulation_pos
  arc_period arc_length arc_continuity free_entry Traces)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2300000

variable {b s t u : ℝ} {n : Medium} {U : Traces}

open Classical in
def rate (b : ℝ) (n : Medium) (s t : ℝ) : ℝ :=
  if boundaryPoint b s = boundaryPoint b t then 0 else -deriv (parameter b n s) t

theorem unwrap (hb : 0 < b) (he : boundaryPoint b s ≠ boundaryPoint b t) :
    ∃ u ∈ Ioo (0:ℝ) (circulation b),
      ∀ w : ℝ, boundaryPoint b (s + (u+(w-t))) = boundaryPoint b w := by
  let j : ℤ := ⌊(t-s)/circulation b⌋
  let u := t-s-(j:ℝ)*circulation b
  have hL := circulation_pos hb
  have h₁ : (j:ℝ) ≤ (t-s)/circulation b := Int.floor_le _
  have h₂ : (t-s)/circulation b < (j:ℝ)+1 := Int.lt_floor_add_one _
  have hu : 0 ≤ u := sub_nonneg.mpr ((le_div_iff₀ hL).mp h₁)
  have hu' : u < circulation b := by unfold u; linarith [(div_lt_iff₀ hL).mp h₂]
  have hw (w : ℝ) : boundaryPoint b (s+(u+(w-t))) = boundaryPoint b w := by
    have hv := (arc_period hb).zsmul j (s+(u+(w-t)))
    rw [zsmul_eq_mul,show s+(u+(w-t))+(j:ℝ)*circulation b = w by unfold u; ring] at hv
    exact hv.symm
  refine ⟨u,⟨hu.lt_of_ne ?_,hu'⟩,hw⟩
  intro hz
  exact he (by simpa only [← hz,sub_self,add_zero] using hw t)

theorem parameter_unwrap (hb : 0 < b) (n : Medium)
    (he : boundaryPoint b s ≠ boundaryPoint b t) :
    ∃ u ∈ Ioo (0:ℝ) (circulation b), boundaryPoint b (s+u) = boundaryPoint b t ∧
      parameter b n s =ᶠ[𝓝 t] fun w => incidence b n.n s (u+(w-t)) := by
  obtain ⟨v,hv,hw⟩ := unwrap hb he
  have ht : Tendsto (fun w => v+(w-t)) (𝓝 t) (𝓝 v) := by
    simpa [Pi.add_def,Pi.sub_def] using ((continuous_const.add (continuous_id.sub continuous_const) :
      Continuous (fun w : ℝ => v+(w-t))).tendsto t)
  refine ⟨v,hv,by simpa using hw t,?_⟩
  filter_upwards [ht.eventually (isOpen_Ioo.mem_nhds hv)] with w h
  rw [incidence_open _ h]
  exact rate_point n s (hw w).symm

theorem rate_free (hb : 1 < b) (n : Medium) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t, ‖boundaryPoint b t - boundaryPoint b s‖ < ε →
      rate b n s t = ‖boundaryPoint b t - boundaryPoint b s‖/(4*b^2) := by
  obtain ⟨ε,hε,hfree⟩ := free_entry hb (collar n b)
  have hb' := zero_lt_one.trans hb
  refine ⟨ε,hε,?_⟩
  intro s t ht
  by_cases he : boundaryPoint b s = boundaryPoint b t
  · simp [rate,he]
  obtain ⟨v,hv,hv',hw⟩ := parameter_unwrap hb' n he
  let A := fun w => v+(w-t)
  have ha : HasDerivAt A 1 t := ((hasDerivAt_id' t).sub_const t).const_add v
  have ha' : A t = v := by simp [A]
  have hc : ContinuousAt (fun w => ‖boundaryPoint b (s+A w) - boundaryPoint b s‖) t :=
    (((boundary_continuous b).continuousAt.comp
      (continuousAt_const.add ha.continuousAt)).sub continuousAt_const).norm
  have hx : ‖boundaryPoint b (s+A t) - boundaryPoint b s‖ < ε := by rw [ha',hv']; exact ht
  have hu : parameter b n s =ᶠ[𝓝 t] fun w => Real.cos (A w/(2*b)) := by
    have ht' : A t ∈ Ioo (0:ℝ) (circulation b) := by rw [ha']; exact hv
    filter_upwards [hw,ha.continuousAt.eventually (isOpen_Ioo.mem_nhds ht'),
      hc.eventually (gt_mem_nhds hx)] with w hw' hm h
    exact hw'.trans (hfree s _ hm h)
  have hlen : ‖boundaryPoint b t - boundaryPoint b s‖ = 2*b*Real.sin (v/(2*b)) := by
    have he' := arc_length (s:=s) (t:=s+v) hb' (by simpa using hv)
    rw [hv',add_sub_cancel_left] at he'
    exact he'
  rw [rate,if_neg he,((ha.div_const (2*b)).cos.congr_of_eventuallyEq hu).deriv,
    ha',hlen]
  field_simp
  <;> ring

theorem rate_touch (hb : 1 < b) (n : Medium) (he : boundaryPoint b s = boundaryPoint b t) :
    ContinuousAt (Function.uncurry (rate b n)) (s,t) := by
  obtain ⟨ε,hε,hf⟩ := rate_free hb n
  have hh : ‖boundaryPoint b t - boundaryPoint b s‖ < ε := by simpa [he] using hε
  apply ((arc_continuity b).div_const (4*b^2)).continuousAt.congr_of_eventuallyEq
  filter_upwards [((arc_continuity b).tendsto (s,t)).eventually (gt_mem_nhds hh)] with q hq
  exact hf _ _ hq

#print axioms rate_free
#print axioms rate_touch
end Helmholtz.Simple.Upper.Incoming.Boundary
end
