import PicardLimit

/- Uniform dependence on the initial data and on a second vector
field. Only the first vector field needs a global Lipschitz bound.
The defect estimate is required on the second path alone. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem path_integral {X V : ℝ → E} (hV : Continuous V)
    (h : ∀ s, HasDerivAt X (V s) s) (t : ℝ) :
    X t = X 0 + ∫ s in (0:ℝ)..t, V s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    (hV.intervalIntegrable _ _)]
  abel

theorem compare_at {F : E → E} {X Y V : ℝ → E}
    (hF : Continuous F) (hV : Continuous V)
    (h : ∀ s, HasDerivAt X (F (X s)) s) (k : ∀ s, HasDerivAt Y (V s) s)
    {K D δ : ℝ} (hK : 1 ≤ K) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hL : ∀ x y, ‖F x-F y‖ ≤ (K/2)*‖x-y‖)
    (t : ℝ) (he : ∀ s ∈ uIcc 0 t, ‖F (Y s)-V s‖ ≤ δ)
    (hb : ∀ s ∈ uIcc 0 t, ‖X s-Y s‖ ≤ D*Real.exp (K*|s|)) :
    ‖X t-Y t‖ ≤ (‖X 0-Y 0‖+D/2+δ)*Real.exp (K*|t|) := by
  have hp : 0 ≤ K := zero_le_one.trans hK
  have hc : Continuous (fun s => F (X s)) :=
    hF.comp (continuous_iff_continuousAt.mpr fun s => (h s).continuousAt)
  have hi := weighted_integral (K := K) (hc.sub hV) (by positivity : 0 ≤ D/2+δ) t
  have ha (s : ℝ) (hs : s ∈ uIcc 0 t) :
      ‖F (X s)-V s‖ ≤ (D/2+δ)*K*Real.exp (K*|s|) := by
    have hl := (hL (X s) (Y s)).trans (mul_le_mul_of_nonneg_left (hb s hs) (by positivity))
    have hm := (he s hs).trans ((le_mul_of_one_le_right hδ hK).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
        (by positivity : 0 ≤ K*|s|))))
    have hv := norm_sub_le (F (X s) - F (Y s)) (V s - F (Y s))
    rw [sub_sub_sub_cancel_right,norm_sub_rev (V s)] at hv
    linarith
  have heq : X t - Y t = X 0-Y 0 + ∫ s in (0:ℝ)..t, F (X s)-V s := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hV.intervalIntegrable _ _)]
    conv_lhs => rw [path_integral hc h t,path_integral hV k t]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  have h₀ := le_mul_of_one_le_right (norm_nonneg (X 0-Y 0))
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ K*|t|))
  refine (add_le_add h₀ (hi ha)).trans_eq ?_
  ring

theorem compare_paths {F : E → E} {X Y V : ℝ → E}
    (hF : Continuous F) (hV : Continuous V)
    (h : ∀ s, HasDerivAt X (F (X s)) s) (k : ∀ s, HasDerivAt Y (V s) s)
    {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hL : ∀ x y, ‖F x-F y‖ ≤ (K/2)*‖x-y‖)
    (t : ℝ) (he : ∀ s ∈ uIcc 0 t, ‖F (Y s)-V s‖ ≤ δ) :
    ‖X t-Y t‖ ≤ 2*(‖X 0-Y 0‖+δ)*Real.exp (K*|t|) := by
  let f := fun s => ‖X s-Y s‖ / Real.exp (K*|s|)
  have hx : Continuous X := continuous_iff_continuousAt.mpr fun s => (h s).continuousAt
  have hy : Continuous Y := continuous_iff_continuousAt.mpr fun s => (k s).continuousAt
  have hf : Continuous f :=
    (hx.sub hy).norm.div (Real.continuous_exp.comp
      (continuous_const.mul continuous_id.abs)) (fun _ => (Real.exp_pos _).ne')
  obtain ⟨s,hs,hm⟩ := isCompact_uIcc.exists_isMaxOn
    ⟨t,show t ∈ uIcc (0:ℝ) t from right_mem_uIcc⟩ hf.continuousOn
  have hd : 0 ≤ f s := by unfold f; positivity
  have hu : uIcc 0 s ⊆ uIcc 0 t := by
    intro r hr
    rcases le_total 0 t with ht|ht
    · rw [uIcc_of_le ht] at hs ⊢
      rw [uIcc_of_le hs.1] at hr
      exact ⟨hr.1,hr.2.trans hs.2⟩
    · rw [uIcc_of_ge ht] at hs ⊢
      rw [uIcc_of_ge hs.2] at hr
      exact ⟨hs.1.trans hr.1,hr.2⟩
  have hb (u : ℝ) (hu' : u ∈ uIcc 0 s) :
      ‖X u-Y u‖ ≤ f s * Real.exp (K*|u|) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hm (hu hu'))
  have hv := compare_at hF hV h k hK hd hδ hL s (fun u h' => he u (hu h')) hb
  have ha : f s ≤ ‖X 0-Y 0‖+f s/2+δ := (div_le_iff₀ (Real.exp_pos _)).mpr hv
  exact (div_le_iff₀ (Real.exp_pos _)).mp
    ((hm (show t ∈ uIcc 0 t from right_mem_uIcc)).trans (by linarith))

theorem path_unique {F : E → E} {X Y : ℝ → E} (hF : Continuous F)
    (h : ∀ s, HasDerivAt X (F (X s)) s) (k : ∀ s, HasDerivAt Y (F (Y s)) s)
    {K : ℝ} (hK : 1 ≤ K) (hL : ∀ x y, ‖F x-F y‖ ≤ (K/2)*‖x-y‖)
    (ha : X 0 = Y 0) : X = Y := by
  have hy : Continuous Y := continuous_iff_continuousAt.mpr fun s => (k s).continuousAt
  funext t
  have he := compare_paths hF (hF.comp hy) h k hK (le_refl 0) hL t (by intros; simp)
  simpa [ha,sub_eq_zero] using he

#print axioms path_integral
#print axioms compare_at
#print axioms compare_paths
#print axioms path_unique
end Helmholtz.Flow
end
