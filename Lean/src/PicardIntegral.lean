import PicardStability

/- Comparison for an integrably forced trajectory. The growth rate
is taken from the unforced field. This keeps total curvature in L¹. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]


theorem compare_integral {F : E → E} {X Y V : ℝ → E}
    (hF : Continuous F) (hV : Continuous V)
    (h : ∀ s, HasDerivAt X (F (X s)) s) (k : ∀ s, HasDerivAt Y (V s) s)
    {K : ℝ} (hK : 1 ≤ K) (hL : ∀ x y, ‖F x-F y‖ ≤ (K/2)*‖x-y‖)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖X t-Y t‖ ≤ 2*(‖X 0-Y 0‖ + ∫ s in (0:ℝ)..t, ‖F (Y s)-V s‖)*Real.exp (K*t) := by
  have hx : Continuous X := continuous_iff_continuousAt.mpr fun s => (h s).continuousAt
  have hy : Continuous Y := continuous_iff_continuousAt.mpr fun s => (k s).continuousAt
  have hfy : Continuous (fun s => F (Y s)) := hF.comp hy
  let W := fun s => F (Y s)-V s
  have hw : Continuous W := hfy.sub hV
  let L := ∫ s in (0:ℝ)..t, ‖W s‖
  have hl : 0 ≤ L := intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _)
  let f := fun r => ‖X r-Y r‖/Real.exp (K*r)
  have hf : Continuous f := (hx.sub hy).norm.div (by fun_prop) (fun _ => (Real.exp_pos _).ne')
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn
    ⟨t,right_mem_Icc.mpr ht⟩ hf.continuousOn
  have hd : 0 ≤ f s := by unfold f; positivity
  have hp := zero_le_one.trans hK
  have hW : ‖∫ r in (0:ℝ)..s, W r‖ ≤ L := by
    apply (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (hw.norm.intervalIntegrable (μ := volume) 0 s) (hw.norm.intervalIntegrable s t)
    have hj : 0 ≤ ∫ r in s..t, ‖W r‖ :=
      intervalIntegral.integral_nonneg hs.2 (fun _ _ => norm_nonneg _)
    exact (le_add_of_nonneg_right hj).trans_eq hi
  have hb (u : ℝ) (hu : u ∈ uIcc 0 s) : ‖X u-Y u‖ ≤ f s * Real.exp (K*|u|) := by
    rw [uIcc_of_le hs.1] at hu
    rw [abs_of_nonneg hu.1]
    exact (div_le_iff₀ (Real.exp_pos _)).mp (hm ⟨hu.1,hu.2.trans hs.2⟩)
  have ha := step_bound hF hx hy hd hL (X 0) s hb hp
  rw [abs_of_nonneg hs.1] at ha
  have he : X s - Y s = (step F (X 0) X s - step F (X 0) Y s) +
      ((X 0-Y 0) + ∫ r in (0:ℝ)..s, W r) := by
    unfold step W
    rw [intervalIntegral.integral_sub (hfy.intervalIntegrable _ _) (hV.intervalIntegrable _ _)]
    conv_lhs => rw [path_integral (hF.comp hx) h s,path_integral hV k s]
    simp only [Function.comp_apply]
    abel
  have hu : ‖X s-Y s‖ ≤ (f s/2)*Real.exp (K*s) + (‖X 0-Y 0‖+L) := by
    rw [he]
    exact (norm_add_le _ _).trans
      (add_le_add ha ((norm_add_le _ _).trans (add_le_add le_rfl hW)))
  have hv : f s ≤ f s/2 + (‖X 0-Y 0‖+L) := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    rw [add_mul]
    exact hu.trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (mul_nonneg hp hs.1))))
  have ht' : f t ≤ 2*(‖X 0-Y 0‖+L) :=
    (hm (right_mem_Icc.mpr ht)).trans (by linarith)
  exact (div_le_iff₀ (Real.exp_pos _)).mp ht'

#print axioms compare_integral
end Helmholtz.Flow
end
