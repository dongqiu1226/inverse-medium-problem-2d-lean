import CloseRegular

/-! Appendix B.2, regularity of the fixed branch. The prescribed
contraction need only be defined on an open set. The comparison
with the branch from the implicit function theorem uses uniqueness
inside that set, without assuming continuity of the fixed points. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge.BVP
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def linearUnit (L : E →L[ℝ] E) (h : IsUnit L) : E ≃L[ℝ] E where
  toFun := L
  map_add' := map_add L
  map_smul' := map_smul L
  invFun := fun x => (Ring.inverse L : E →L[ℝ] E) x
  left_inv x := by
    change (Ring.inverse L * L) x = x
    rw [Ring.inverse_mul_cancel _ h] <;> rfl
  right_inv x := by
    change (L * Ring.inverse L) x = x
    rw [Ring.mul_inverse_cancel _ h] <;> rfl
  continuous_toFun := L.continuous
  continuous_invFun := (Ring.inverse L).continuous

private theorem small_derivative {F : E → E} {c : ℝ} {x : E} {L : E →L[ℝ] E}
    (hd : HasFDerivAt F L x) (hc : 0 ≤ c)
    (hl : ∀ᶠ y in 𝓝 x, ‖F y - F x‖ ≤ c * ‖y-x‖) : ‖L‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    have h : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  apply le_of_tendsto ((hd.hasLineDerivAt v).tendsto_slope_zero.norm)
  filter_upwards [self_mem_nhdsWithin,ht.eventually hl] with t h₀ h
  have hne : t ≠ 0 := h₀
  rw [add_sub_cancel_left,norm_smul] at h
  change ‖t⁻¹ • (F (x+t • v)-F x)‖ ≤ c * ‖v‖
  rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hne),mul_left_comm]
  exact h
end

theorem smooth_contraction : SmoothContraction := by
  intro E _ _ _ r I D T w c hr hI hD hc h₁ hT hL hw u hu
  filter_upwards [hI.mem_nhds hu] with t ht
  let x := w t
  have hx : x ∈ D := (hw _ ht).1
  have hs := (hT t ht x hx).at_point
  have hn : (r:ℕ∞ω) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  let R := fun q : ℝ × E => q.2 - T q
  have hR : ContDiffAt ℝ r R (t,x) := contDiffAt_snd.sub hs
  let A := fderiv ℝ T (t,x) ∘L ContinuousLinearMap.inr ℝ ℝ E
  have ha : HasFDerivAt (fun y => T (t,y)) A x :=
    (hs.differentiableAt hn).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)
  have hA : ‖A‖ ≤ c := small_derivative ha hc (by
    filter_upwards [hD.mem_nhds hx] with y hy
    exact hL t ht y hy x hx)
  have hB : IsUnit (1 - A) := isUnit_one_sub_of_norm_lt_one (hA.trans_lt h₁)
  have hd := (hR.differentiableAt hn).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)
  have hi : (fderiv ℝ R (t,x) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible :=
    ⟨linearUnit _ hB,((hasFDerivAt_id x).sub ha).unique hd⟩
  let Q := hR.implicitFunction hn hi
  have hQ : ContDiffAt ℝ r Q t := hR.contDiffAt_implicitFunction hn hi
  have he : Q t = x := hR.implicitFunction_apply_self hn hi
  have hq : Q t ∈ D := he.symm ▸ hx
  have hz : R (t,x) = 0 := sub_eq_zero.mpr (hw t ht).2.symm
  apply hQ.congr_of_eventuallyEq
  filter_upwards [hI.mem_nhds ht,hQ.continuousAt.eventually (hD.mem_nhds hq),
    hR.eventually_apply_implicitFunction hn hi] with s hsi hs' hf
  have hp : Q s = T (s,Q s) := sub_eq_zero.mp (hf.trans hz)
  have h := hL s hsi (w s) (hw s hsi).1 _ hs'
  rw [(hw s hsi).2,← hp] at h
  by_contra hne
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) h₁).not_ge h

#print axioms smooth_contraction
end Helmholtz.Concentration.BTwo.Ge.BVP
end
