import MediumEscape

/- Geometric estimates for Sections 2 and 5, small perturbations only.
A quantitative two-point estimate for trajectories with common initial
position. The maximal deviation is taken on the actual compact time
interval. The two input errors will be obtained from Hamilton's equations. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

theorem increment_bound {g : ℝ → Plane} {T C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt g v t ∧ ‖v‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖g t - g 0‖ ≤ t*C := by
  have hf (s : ℝ) (hs : s ∈ Icc 0 T) : DifferentiableAt ℝ g s := by
    obtain ⟨v,hv,_⟩ := h s hs
    exact hv.differentiableAt
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) : ‖deriv g s‖ ≤ C := by
    obtain ⟨v,hv,hb⟩ := h s hs
    rwa [hv.deriv]
  have hi : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have he := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le hf hb hi ht
  simpa only [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_comm C t] using he

/-- The errors use the same norm of the position and momentum differences.
The constant 1/100 is absolute and the interval may be arbitrarily short. -/
theorem short_separation {Z W : ℝ → Plane} {T : ℝ} (hT : 0 ≤ T) (hT' : T ≤ 2)
    (h₀ : Z 0 = 0)
    (h : ∀ t ∈ Icc 0 T, ∃ v w : Plane, HasDerivAt Z v t ∧ HasDerivAt W w t ∧
      ‖v-(2:ℝ) • W t‖ ≤ (‖Z t‖+‖W t‖)/100 ∧
      ‖w‖ ≤ (‖Z t‖+‖W t‖)/100) :
    ∀ t ∈ Icc 0 T, t*‖W 0‖ ≤ ‖Z t‖ ∧ ‖Z t‖ ≤ 3*t*‖W 0‖ ∧
      ‖W t-W 0‖ ≤ t * ‖W 0‖ / 10 ∧
      ‖Z t-(2*t) • W 0‖ ≤ 3/10 * (t * ‖W 0‖) := by
  let A := fun t => ‖Z t‖ + ‖W t‖
  have hc : ContinuousOn A (Icc 0 T) := by
    intro t ht
    obtain ⟨v,w,hv,hw,_⟩ := h t ht
    exact (hv.continuousAt.norm.add hw.continuousAt.norm).continuousWithinAt
  have hi : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hi⟩ hc
  let M := A u
  have hm : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hmt (t : ℝ) (ht : t ∈ Icc 0 T) : ‖Z t‖+‖W t‖ ≤ M := hmax ht
  have hW (t : ℝ) (ht : t ∈ Icc 0 T) : ‖W t-W 0‖ ≤ t*(M/100) := by
    apply increment_bound (by positivity) _ ht
    intro s hs
    obtain ⟨v,w,_,hw,_,hw'⟩ := h s hs
    exact ⟨w,hw,hw'.trans (div_le_div_of_nonneg_right (hmt s hs) (by norm_num))⟩
  let F := fun t : ℝ => Z t - (2*t) • W 0
  have hZ (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖Z t - (2*t) • W 0‖ ≤ t*(M/20) := by
    have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
        ∃ v, HasDerivAt F v s ∧ ‖v‖ ≤ M/20 := by
      obtain ⟨v,w,hv,_,h₁,_⟩ := h s hs
      have hlinear : HasDerivAt (fun y : ℝ => (2*y) • W 0) ((2:ℝ) • W 0) s := by
        simpa only [mul_one] using (((hasDerivAt_id' s).const_mul 2).smul_const (W 0))
      refine ⟨_,hv.sub hlinear,?_⟩
      have he : v-(2:ℝ) • W 0 = (v-(2:ℝ) • W s) + (2:ℝ) • (W s - W 0) := by
        rw [smul_sub]
        abel
      rw [he]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [hmt s hs,hW s hs,mul_le_mul_of_nonneg_right (hs.2.trans hT') hm]
    have hb := increment_bound (by positivity) hd ht
    simpa [F,h₀] using hb
  have hlin (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖(2*t) • W 0‖ = 2*t*‖W 0‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
  have hsum (t : ℝ) (ht : t ∈ Icc 0 T) : ‖Z t‖ ≤ t*(M/20)+2*t*‖W 0‖ := by
    have ha := norm_add_le (Z t-(2*t) • W 0) ((2*t) • W 0)
    rw [sub_add_cancel,hlin t ht] at ha
    exact ha.trans (add_le_add (hZ t ht) le_rfl)
  have hcap : M ≤ 6*‖W 0‖ := by
    have hv := norm_add_le (W u-W 0) (W 0)
    rw [sub_add_cancel] at hv
    have he : M = ‖Z u‖ + ‖W u‖ := rfl
    have hu' := hu.2.trans hT'
    linarith [hW u hu,hsum u hu,mul_le_mul_of_nonneg_right hu' hm,
      mul_le_mul_of_nonneg_right hu' (norm_nonneg (W 0)),norm_nonneg (W 0)]
  intro t ht
  have hb := mul_le_mul_of_nonneg_left hcap ht.1
  have hn := mul_nonneg ht.1 (norm_nonneg (W 0))
  have hl := norm_sub_le (Z t) (Z t-(2*t) • W 0)
  rw [sub_sub_cancel,hlin t ht] at hl
  exact ⟨by linarith [hZ t ht],by linarith [hsum t ht],by linarith [hW t ht],
    by linarith [hZ t ht]⟩

#print axioms increment_bound
#print axioms short_separation
end Helmholtz.Concentration.Virial
end
