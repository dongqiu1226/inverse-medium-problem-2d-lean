import Helmholtz.CauchyJump

/- Appendix B.1. Subtract the value at the moving real part of the pole.
This keeps the domination uniform even for tangential approaches. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace Helmholtz.Concentration.Lines

theorem bump_support : tsupport (Poles.bump : ℝ → ℝ) ⊆ Ioo (-1) 1 := by
  rw [Poles.bump.tsupport_eq]
  intro t ht
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
  change |t| ≤ 1/2 at ht
  exact abs_lt.mp (ht.trans_lt (by norm_num))

theorem transform_enlarged (l : ℕ) (w : ℂ) :
    transform (jet l) w = ∫ t in (-2:ℝ)..2, (jet l t : ℂ) * (w-(t:ℂ))⁻¹ := by
  let f : ℝ → ℂ := fun t => (jet l t : ℂ) * (w-(t:ℂ))⁻¹
  have hs : Function.support f ⊆ Ioo (-1) 1 := by
    intro t ht
    by_contra h
    exact ht (by simp [f,jet,Poles.jets_zero bump_support l h])
  have h₁ : Function.support f ⊆ Ioc (-1) 1 :=
    fun _ h => ⟨(hs h).1,(hs h).2.le⟩
  have h₂ : Function.support f ⊆ Ioc (-2) 2 := by
    intro t h
    obtain ⟨ha,hb⟩ := hs h
    constructor <;> linarith
  exact (intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) h₁).trans
    (intervalIntegral.integral_eq_integral_of_support_subset h₂).symm

def regularPart (l : ℕ) (w : ℂ) (t : ℝ) : ℂ :=
  ((jet l t:ℂ) - (jet l w.re:ℂ)) * (w-(t:ℂ))⁻¹

theorem regular_continuous (l : ℕ) {e : ℝ} {w : ℂ} (hw : 0 < e*w.im) :
    Continuous (regularPart l w) :=
  ((continuous_ofReal.comp (jet_continuous l)).sub continuous_const).mul (cauchy_continuous hw)

theorem regular_bound (l : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, w.re ∈ Icc (-2:ℝ) 2 →
      ∀ t ∈ Icc (-2:ℝ) 2, ‖regularPart l w t‖ ≤ M := by
  have hd : Differentiable ℝ (jet l) := by
    have h : ContDiff ℝ (↑(l+1 : ℕ)) (Poles.bump : ℝ → ℝ) := by
      rw [← WithTop.coe_natCast]
      exact Poles.bump.contDiff
    exact h.differentiable_iteratedDeriv l (Nat.cast_lt.mpr (Nat.lt_succ_self l))
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (-2:ℝ) 2)).exists_bound_of_continuousOn
    (jet_continuous (l+1)).continuousOn
  have hb : ∀ y ∈ Icc (-2:ℝ) 2, ‖deriv (jet l) y‖ ≤ M := by
    intro y hy
    simpa only [jet,iteratedDeriv_succ] using hM y hy
  have h₀ : 0 ≤ M := (norm_nonneg _).trans (hb 0 (by constructor <;> norm_num))
  refine ⟨M,h₀,?_⟩
  intro w hw t ht
  have h := (convex_Icc (-2:ℝ) 2).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hd y) hb hw ht
  have hr : ‖t-w.re‖ ≤ ‖w-(t:ℂ)‖ := by
    rw [norm_sub_rev,Real.norm_eq_abs]
    simpa only [sub_re,ofReal_re] using abs_re_le_norm (w-(t:ℂ))
  unfold regularPart
  rw [← Complex.ofReal_sub,norm_mul,norm_inv,Complex.norm_real]
  by_cases hn : w-(t:ℂ) = 0
  · simpa [hn] using h₀
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr
    (h.trans (mul_le_mul_of_nonneg_left hr h₀))

theorem regular_split (l : ℕ) {e : ℝ} {w : ℂ} (hw : 0 < e*w.im) :
    transform (jet l) w =
      (∫ t in (-2:ℝ)..2, regularPart l w t) + (jet l w.re : ℂ) * jumpLog e w := by
  have h₁ := (continuous_ofReal.comp (jet_continuous l)).mul (cauchy_continuous hw)
  have h₂ := (continuous_const (y := (jet l w.re:ℂ))).mul (cauchy_continuous hw)
  rw [transform_enlarged, ← integral_cauchy hw, ← intervalIntegral.integral_const_mul]
  simp_rw [regularPart, sub_mul]
  rw [intervalIntegral.integral_sub
    (f := fun t : ℝ => (jet l t : ℂ) * (w - (t:ℂ))⁻¹)
    (g := fun t : ℝ => (jet l w.re : ℂ) * (w - (t:ℂ))⁻¹)
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  exact (sub_add_cancel _ _).symm

theorem regular_limit {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]
    (l : ℕ) {e T : ℝ} (ht : |T| ≤ 1) {W : ι → ℂ}
    (hw : Tendsto W F (𝓝 (T:ℂ))) (hs : ∀ᶠ z in F, 0 < e*(W z).im) :
    Tendsto (fun z => ∫ t in (-2:ℝ)..2, regularPart l (W z) t) F
      (𝓝 ((∫ t in (-2:ℝ)..2, (jet l t-jet l T)/(T-t) : ℝ) : ℂ)) := by
  obtain ⟨M,_,hb⟩ := regular_bound l
  have hre : Tendsto (fun z => (W z).re) F (𝓝 T) := by
    simpa only [Function.comp_def, ofReal_re] using (continuous_re.tendsto (T:ℂ)).comp hw
  have hi : ∀ᶠ z in F, (W z).re ∈ Ioo (-2:ℝ) 2 := by
    obtain ⟨ha,hb'⟩ := abs_le.mp ht
    exact hre.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun z t => regularPart l (W z) t) (fun _ => M) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hs] with z hz using (regular_continuous l hz).aestronglyMeasurable
  · filter_upwards [hi] with z hz
    exact Filter.Eventually.of_forall fun t ht' => hb (W z) (Ioo_subset_Icc_self hz) t
      (by rw [uIoc_of_le (by norm_num : (-2:ℝ) ≤ 2)] at ht'
          exact ⟨ht'.1.le,ht'.2⟩)
  · have hn : ∀ᵐ t : ℝ ∂volume, t ≠ T := by simp [ae_iff]
    filter_upwards [hn] with t hne
    intro _
    have hd : (T:ℂ)-(t:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
    have hnum : Tendsto (fun z => (jet l t:ℂ) - (jet l (W z).re:ℂ)) F
        (𝓝 ((jet l t:ℂ) - (jet l T:ℂ))) :=
      tendsto_const_nhds.sub ((continuous_ofReal.tendsto _).comp
        (((jet_continuous l).tendsto _).comp hre))
    simpa only [regularPart,div_eq_mul_inv,ofReal_mul,ofReal_sub,ofReal_inv] using
      hnum.mul ((hw.sub (tendsto_const_nhds (x := (t:ℂ)))).inv₀ hd)

theorem cauchy_trace {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]
    (l : ℕ) {e T : ℝ} (he : e = 1 ∨ e = -1) (ht : |T| ≤ 1) {W : ι → ℂ}
    (hw : Tendsto W F (𝓝 (T:ℂ))) (hs : ∀ᶠ z in F, 0 < e*(W z).im) :
    Tendsto (fun z => transform (jet l) (W z)) F
      (𝓝 ((Poles.principal l T:ℂ) - (e:ℂ) * Real.pi * (jet l T:ℂ) * I)) := by
  have h₁ := regular_limit l ht hw hs
  have h₂ := ((continuous_ofReal.comp ((jet_continuous l).comp continuous_re)).tendsto
    (T:ℂ)).comp hw
  have h₃ := (jumpLog_continuous he ht).tendsto.comp hw
  have h := h₁.add (h₂.mul h₃)
  simp only [Function.comp_apply, Function.comp_def, ofReal_re, jumpLog_value he ht] at h
  have heq : (Poles.principal l T:ℂ) - (e:ℂ) * Real.pi * (jet l T:ℂ) * I =
      ((∫ t in (-2:ℝ)..2, (jet l t-jet l T)/(T-t) : ℝ):ℂ) +
        (jet l T:ℂ) * ((Real.log ((2+T)/(2-T)):ℂ) - (e:ℂ)*Real.pi*I) := by
    rw [Poles.principal,if_neg (not_lt.mpr ht),ofReal_add,ofReal_mul]
    unfold jet
    ring
  rw [heq]
  apply h.congr'
  filter_upwards [hs] with z hz using (regular_split l hz).symm

#print axioms bump_support
#print axioms transform_enlarged
#print axioms regular_continuous
#print axioms regular_bound
#print axioms regular_split
#print axioms regular_limit
#print axioms cauchy_trace
end Helmholtz.Concentration.Lines
end
