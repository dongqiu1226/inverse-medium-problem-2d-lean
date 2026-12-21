import Helmholtz.VariableGronwall

/-!
Appendix A, lines 2682–2701 and 2804–2812.
An integrating factor handles the time-dependent coefficient in the integral
inequality. In particular the constant-coefficient Lipschitz theorem is not
being applied to a rough vector field. Continuity below is for each *fixed*
mollification scale. The graph trace estimate remains a separate input.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Helmholtz.Flow

/-- A variable-coefficient Grönwall inequality on every compact time interval. -/
theorem integral_gronwall {u k : ℝ → ℝ} {A T : ℝ}
    (hT : 0 ≤ T) (hu : Continuous u) (hk : Continuous k)
    (hpos : ∀ x ∈ Icc 0 T, 0 ≤ k x)
    (hsub : ∀ x ∈ Icc 0 T, u x ≤ A + ∫ s in (0 : ℝ)..x, k s * u s) :
    u T ≤ A * Real.exp (∫ s in (0 : ℝ)..T, k s) := by
  exact PDE.Analysis.Evolution.le_mul_exp_integral_of_le_const_add_intervalIntegral
    hT hu.continuousOn hk.continuousOn hpos hsub T (right_mem_Icc.mpr hT)

/-- A common scale argument for both logarithmic losses p=1/2 and p=2/3.
Parameter t is log(e/ε). There is no assumption that C or D is small. -/
theorem scale_decay {α p : ℝ} (hα : 0 < α) (hp : p < 1) (C D : ℝ) :
    Tendsto (fun t : ℝ => C * Real.exp (1 - t) ^ α * Real.exp (D * t ^ p))
      atTop (𝓝 0) := by
  have hsmall : Tendsto (fun t : ℝ => D * t ^ (p - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).const_mul D
    simpa only [neg_sub, mul_zero] using h
  have hbig : Tendsto (fun t : ℝ => (1 - t) * α + D * t ^ p) atTop atBot := by
    refine tendsto_atBot.mpr ?_
    intro b
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_ge_atTop ((α - b) / (α / 2)),
      hsmall.eventually (gt_mem_nhds (half_pos hα))] with t ht htb hD
    have ht' := (div_le_iff₀ (half_pos hα)).mp htb
    change D * t ^ (p - 1) < α / 2 at hD
    rw [Real.rpow_sub_one ht.ne', ← mul_div_assoc] at hD
    have hDt := (div_lt_iff₀ ht).mp hD
    linarith only [hDt, ht']
  have hlim := (Real.tendsto_exp_atBot.comp hbig).const_mul C
  simp only [Function.comp_def, mul_zero] at hlim
  refine hlim.congr' (Eventually.of_forall ?_)
  intro t
  rw [Real.exp_add, Real.exp_mul (1 - t) α, ← mul_assoc]

/-- Lines 2687–2699. Each scale may have its own coefficient. The only
uniform control required on that coefficient is the bound on its integral. -/
theorem uniqueness_from_trace {u : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {T A D α : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hα : 0 < α)
    (hu : Continuous u) (huT : 0 ≤ u T)
    (h : ∀ᶠ t : ℝ in atTop, Continuous (k t) ∧ (∀ x ∈ Icc 0 T, 0 ≤ k t x) ∧
      (∫ s in (0 : ℝ)..T, k t s) ≤ D * t ^ (1 / 2 : ℝ) ∧
      (∀ x ∈ Icc 0 T, u x ≤ A * Real.exp (1 - t) ^ α +
        ∫ s in (0 : ℝ)..x, k t s * u s)) :
    u T = 0 := by
  refine le_antisymm (ge_of_tendsto
    (scale_decay hα (by norm_num : (1/2 : ℝ) < 1) A D) ?_) huT
  filter_upwards [h] with t ht
  obtain ⟨hcont, hpos, hb, hinter⟩ := ht
  exact (integral_gronwall hT hu hcont hpos hinter).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb)
      (mul_nonneg hA (Real.rpow_nonneg (Real.exp_pos _).le _)))

/-- Lines 2804–2812. A uniform error bound on the directional derivative
can be absorbed simultaneously on every regular curve of one family. -/
theorem curvature_transfer {α C D a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, ∀ W κ r : ℝ, a ≤ W →
      Real.exp (-(D * t ^ (2/3 : ℝ))) ≤ κ →
      |r| ≤ C * Real.exp (1 - t) ^ α → 0 < W * κ + r := by
  filter_upwards [(scale_decay hα (by norm_num : (2/3 : ℝ) < 1) C D).eventually
    (gt_mem_nhds ha)] with t ht
  intro W κ r hW hκ hr
  have h1 : C * Real.exp (1 - t) ^ α < a * Real.exp (-(D * t ^ (2/3 : ℝ))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (lt_div_iff₀ (Real.exp_pos _)).mpr ht
  have h2 := mul_le_mul hW hκ (Real.exp_pos _).le (ha.le.trans hW)
  linarith only [(abs_le.mp hr).1, h1, h2]

#print axioms integral_gronwall
#print axioms scale_decay
#print axioms uniqueness_from_trace
#print axioms curvature_transfer

end Helmholtz.Flow
end
