import ShellFourier

/-!
Compactly supported integration by parts for the cutoff profile.
We differentiate a translated integrand. The dominating function
lives on the compact union of supports over a unit time interval.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

def directional (v : Plane) (m : Plane → ℂ) (ξ : Plane) :=
  fderiv ℝ m ξ v

theorem direction_smooth {m : Plane → ℂ} (hm : ContDiff ℝ ∞ m) (v : Plane) :
    ContDiff ℝ ∞ (directional v m) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ m) := hm.fderiv_right (by simp)
  exact h.clm_apply contDiff_const

theorem direction_compact {m : Plane → ℂ} (hk : HasCompactSupport m) (v : Plane) :
    HasCompactSupport (directional v m) := by
  have hc : HasCompactSupport (fderiv ℝ m) := hk.fderiv ℝ
  have hs : tsupport (directional v m) ⊆ tsupport (fderiv ℝ m) := by
    apply closure_mono
    intro ξ hξ
    change fderiv ℝ m ξ v ≠ 0 at hξ
    change fderiv ℝ m ξ ≠ 0
    exact fun h => hξ (by rw [h]; rfl)
  exact (show IsCompact (tsupport (fderiv ℝ m)) from hc).of_isClosed_subset
    isClosed_closure hs

theorem along_direction {m : Plane → ℂ} (hm : ContDiff ℝ ∞ m)
    (ξ v : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => m (ξ+s • v)) (directional v m (ξ+t • v)) t := by
  have ha : HasDerivAt (fun s : ℝ => ξ+s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add ξ
  exact ((hm.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t ha

theorem translated_bound {m : Plane → ℂ}
    (hc : Continuous m) (hk : HasCompactSupport m) (v : Plane) :
    ∃ b : Plane → ℝ, Integrable b ∧
      ∀ ξ : Plane, ∀ t ∈ Icc (-1:ℝ) 1, ‖m (ξ+t • v)‖ ≤ b ξ := by
  classical
  let F : Plane × ℝ → Plane := fun p => p.1-p.2 • v
  let K := F '' (tsupport m ×ˢ Icc (-1:ℝ) 1)
  have hf : Continuous F := continuous_fst.sub (continuous_snd.smul continuous_const)
  have hK : IsCompact K :=
    ((show IsCompact (tsupport m) from hk).prod isCompact_Icc).image hf
  obtain ⟨C,_,hb⟩ := compact_sup hc hk
  have hi : IntegrableOn (fun _ : Plane => C) K := continuous_const.continuousOn.integrableOn_compact hK
  refine ⟨K.indicator (fun _ => C),hi.integrable_indicator hK.measurableSet,?_⟩
  intro ξ t ht
  by_cases hx : ξ ∈ K
  · rw [Set.indicator_of_mem hx]
    exact hb _
  · rw [Set.indicator_of_notMem hx]
    have hz : m (ξ+t • v) = 0 := by
      by_contra h
      exact hx ⟨(ξ+t • v,t),⟨subset_closure h,ht⟩,by simp [F]⟩
    rw [hz,norm_zero]

/-- No boundary term survives in the derivative of a full-space
translation integral. -/
theorem direction_zero {m : Plane → ℂ} (hm : ContDiff ℝ ∞ m)
    (hk : HasCompactSupport m) (v : Plane) :
    (∫ ξ, directional v m ξ) = 0 := by
  let F := fun (t : ℝ) (ξ : Plane) => m (ξ+t • v)
  let G := fun (t : ℝ) (ξ : Plane) => directional v m (ξ+t • v)
  have hc := (direction_smooth hm v).continuous
  obtain ⟨b,hbi,hb⟩ := translated_bound hc (direction_compact hk v) v
  have hs : Icc (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hF : ∀ᶠ t in 𝓝 (0:ℝ), AEStronglyMeasurable (F t) (volume : Measure Plane) :=
    Filter.Eventually.of_forall fun _ =>
      (hm.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hi : Integrable (F 0) := by
    simpa only [F,zero_smul,add_zero] using hm.continuous.integrable_of_hasCompactSupport hk
  have hG : AEStronglyMeasurable (G 0) (volume : Measure Plane) :=
    (hc.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hdiff (ξ : Plane) (t : ℝ) (_ : t ∈ Icc (-1:ℝ) 1) :
      HasDerivAt (fun r => F r ξ) (G t ξ) t := along_direction hm ξ v t
  obtain ⟨_,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    hF hi hG (Filter.Eventually.of_forall hb) hbi (Filter.Eventually.of_forall hdiff)
  have he : (fun t => ∫ ξ, F t ξ) = fun _ : ℝ => ∫ ξ, m ξ := by
    funext t
    exact integral_add_right_eq_self m (t • v)
  rw [he] at hd
  simpa only [G,zero_smul,add_zero] using
    hd.unique (hasDerivAt_const (0:ℝ) (∫ ξ, m ξ))


def phaseRate (z v : Plane) := ((2*Real.pi*inner ℝ z v : ℝ) : ℂ) * Complex.I

theorem phase_line (z ξ v : Plane) :
    HasDerivAt (fun t : ℝ => posPhase z (ξ+t • v))
      (posPhase z ξ * phaseRate z v) 0 := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ)
      (hasDerivAt_id' (0:ℝ))
  have d := ((h.mul_const (phaseRate z v)).const_add (phaseRate z ξ)).cexp
  have he : (fun t : ℝ => posPhase z (ξ+t • v)) =
      fun t : ℝ => Complex.exp (phaseRate z ξ + (t : ℂ) * phaseRate z v) := by
    funext t
    unfold posPhase phaseRate
    apply congrArg Complex.exp
    rw [inner_add_right,real_inner_smul_right]
    push_cast
    ring
  rw [he]
  simpa [posPhase,phaseRate] using d

theorem phase_compact {m : Plane → ℂ} (hk : HasCompactSupport m) (z : Plane) :
    HasCompactSupport (fun ξ => posPhase z ξ * m ξ) := by
  exact (show IsCompact (tsupport m) from hk).of_isClosed_subset isClosed_closure
    (fun ξ hξ => (support_product (posPhase z) m hξ).2)

private theorem phase_smooth_real (z : Plane) : ContDiff ℝ ∞ (posPhase z) := by
  have h : ContDiff ℝ ∞ (fun ξ : Plane => 2 * Real.pi * inner ℝ z ξ) :=
    contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)
  have h' : ContDiff ℝ ∞ (fun ξ : Plane => Complex.ofRealCLM (2 * Real.pi * inner ℝ z ξ)) :=
    Complex.ofRealCLM.contDiff.comp h
  exact (h'.mul (contDiff_const (c := Complex.I))).cexp

theorem direction_product {m : Plane → ℂ} (hm : ContDiff ℝ ∞ m)
    (v z ξ : Plane) :
    directional v (fun u => posPhase z u * m u) ξ =
      phaseRate z v * (posPhase z ξ * m ξ) + posPhase z ξ * directional v m ξ := by
  have hs := phase_smooth_real z
  have hp := along_direction (hs.mul hm) ξ v 0
  have hd := (phase_line z ξ v).mul (along_direction hm ξ v 0)
  have he := hp.unique hd
  simp only [zero_smul,add_zero] at he
  exact he.trans (by ring)

theorem inverse_direction {m : Plane → ℂ} (hm : ContDiff ℝ ∞ m)
    (hk : HasCompactSupport m) (v z : Plane) :
    inverseIntegral (directional v m) z = -phaseRate z v * inverseIntegral m z := by
  have hs := phase_smooth_real z
  have hi : Integrable (fun ξ => posPhase z ξ * m ξ) := ((phase_cont z).mul hm.continuous).integrable_of_hasCompactSupport
    (phase_compact hk z)
  have hi' : Integrable (fun ξ => posPhase z ξ * directional v m ξ) := ((phase_cont z).mul (direction_smooth hm v).continuous).integrable_of_hasCompactSupport
    (phase_compact (direction_compact hk v) z)
  have he := direction_zero (hs.mul hm) (phase_compact hk z) v
  simp_rw [direction_product hm] at he
  rw [integral_add (hi.const_mul _) hi',integral_const_mul] at he
  unfold inverseIntegral
  rw [neg_mul,eq_neg_iff_add_eq_zero,add_comm]
  exact he

theorem phase_norm (z ξ : Plane) : ‖posPhase z ξ‖ = 1 := by
  simp [posPhase,Complex.norm_exp]

theorem inverse_continuous {m : Plane → ℂ} (hc : Continuous m) (hk : HasCompactSupport m) :
    Continuous (inverseIntegral m) := by
  rw [continuous_iff_continuousAt]
  intro z
  unfold ContinuousAt inverseIntegral
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖m ξ‖) ?_ ?_
    (hc.integrable_of_hasCompactSupport hk).norm ?_
  · exact Filter.Eventually.of_forall fun x =>
      ((phase_cont x).mul hc).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ =>
      Filter.Eventually.of_forall fun ξ => by rw [norm_mul,phase_norm,one_mul]
  · refine Filter.Eventually.of_forall fun ξ => ?_
    have h : Continuous (fun x => posPhase x ξ * m ξ) := by unfold posPhase; fun_prop
    exact h.continuousAt

#print axioms direction_smooth
#print axioms direction_compact
#print axioms along_direction
#print axioms translated_bound
#print axioms direction_zero
#print axioms phase_line
#print axioms phase_compact
#print axioms direction_product
#print axioms inverse_direction
#print axioms phase_norm
#print axioms inverse_continuous

end Helmholtz.Nontrapping.EscapeGraph
end
