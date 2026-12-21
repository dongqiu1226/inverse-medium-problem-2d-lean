import NextA3Disk

/-! Differentiate the moving average under the integral on compact
positive ranges of radii. Inserting a distributional Poisson equation
eliminates derivatives of the field. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic.Poisson
open Set Filter MeasureTheory Metric
open scoped Real Topology ContDiff
open Helmholtz.Concentration.LocalResolvent (lap)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (integral_compact_joint)

def avg (u : Plane → ℂ) (x : Plane) (t : ℝ) := ∫ z, u z * K x t z
def mass := ∫ z : Plane, density (q 0 1 z)

variable {t r : ℝ} {x y : Plane} {u f : Plane → ℂ}

theorem avg_eq (u : Plane → ℂ) (x : Plane) (t : ℝ) :
    avg u x t = ((t:ℂ)^2)⁻¹ * action u density x t := by
  rw [avg,action,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [K,W,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]
  ring

theorem mass_pos : 0 < mass := by
  have hc : Continuous (fun z => density (q 0 1 z)) :=
    hd.smooth.continuous.comp (show Continuous (q 0 1) by unfold q; fun_prop)
  apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
  · exact HasCompactSupport.intro (isCompact_closedBall (0:Plane) 1)
      (fun z hz => hd.off _ (q_large one_pos hz).le)
  · exact fun z => sub_nonneg.mpr (Real.smoothTransition.le_one _)
  · simp [density,q,Real.smoothTransition.zero_of_nonpos (le_refl (0:ℝ))]

theorem avg_limit (hu : Continuous u) (x : Plane) :
    Tendsto (avg u x) (𝓝[>] (0:ℝ)) (𝓝 (u x * (mass:ℂ))) := by
  let F := fun (t : ℝ) (z : Plane) => u (t • z + x) * W density 0 1 z
  have hc : Continuous (fun t => ∫ z, F t z) := by
    apply integral_compact_joint (isCompact_closedBall (0:Plane) 1) F
    · exact (hu.comp (continuous_fst.smul continuous_snd |>.add continuous_const)).mul
        ((hd.reg 0 1).continuous.comp continuous_snd)
    · intro t z hz
      simp only [F,hd.vanish one_pos hz,mul_zero]
  have he : (∫ z, F 0 z) = u x * (mass:ℂ) := by
    simp only [F,zero_smul,zero_add,integral_const_mul,W,mass,integral_complex_ofReal]
  rw [← he]
  have hl : Tendsto (fun t => ∫ z, F t z) (𝓝[>] (0:ℝ)) (𝓝 (∫ z, F 0 z)) :=
    hc.continuousAt.continuousWithinAt
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  let H := fun z => u z * W density x t z
  have h := Measure.integral_comp_smul_of_nonneg volume (fun z => H (z+x)) t (hR := ht'.le)
  rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,integral_add_right_eq_self] at h
  rw [avg_eq]
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e : q x t (t • z+x) = q 0 1 z := by
    simp only [q,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht',
      sub_zero,one_pow,div_one,mul_pow]
    field_simp
  simp only [F,H,W,e]

theorem rate_joint (x : Plane) (ht : 0 < t) :
    ContinuousOn (fun p : ℝ × Plane => rate x p.1 p.2) (Icc (t/2) (2*t) ×ˢ closedBall x (2*t)) := by
  have hc := hd.smooth.continuous
  have h' := (contDiff_infty_iff_deriv.mp hd.smooth).2.continuous
  intro p hp
  have hs : 0 < p.1 := lt_of_lt_of_le (half_pos ht) hp.1.1
  apply ContinuousAt.continuousWithinAt
  unfold rate q
  fun_prop (disch := positivity)

theorem avg_deriv (hu : Continuous u) (x : Plane) (ht : 0 < t) :
    HasDerivAt (avg u x) (∫ z, u z * rate x t z) t := by
  let I := Icc (t/2) (2*t)
  let S := closedBall x (2*t)
  let F := fun (s : ℝ) (z : Plane) => u z * K x s z
  let G := fun (s : ℝ) (z : Plane) => u z * rate x s z
  have hc : ContinuousOn (Function.uncurry G) (I ×ˢ S) :=
    (hu.comp continuous_snd).continuousOn.mul (rate_joint x ht)
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod (isCompact_closedBall x (2*t))).exists_bound_of_continuousOn hc
  have hi : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    refine Eventually.of_forall fun s => Continuous.aestronglyMeasurable (hu.mul ?_)
    exact Complex.continuous_ofReal.comp ((hd.smooth.continuous.comp
      (show Continuous (q x s) from by unfold q; fun_prop)).div_const _)
  have hF : Integrable (F t) volume := by
    refine ((hd.int hu ht x).const_mul (((t:ℂ)^2)⁻¹)).congr (Eventually.of_forall fun z => ?_)
    simp only [F,W,K,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  have hG : AEStronglyMeasurable (G t) volume := by
    have hr : Continuous (rate x t) := by
      have h₁ := hd.smooth.continuous
      have h₂ := (contDiff_infty_iff_deriv.mp hd.smooth).2.continuous
      unfold rate q
      fun_prop
    exact (hu.mul hr).aestronglyMeasurable
  have hbound (z : Plane) (s : ℝ) (hs : s ∈ I) : ‖G s z‖ ≤ cap x (2*t) D z := by
    by_cases hz : z ∈ S
    · rw [cap,indicator_of_mem hz]
      exact hD (s,z) ⟨hs,hz⟩
    have hz' : z ∉ closedBall x s := fun h => hz (closedBall_subset_closedBall hs.2 h)
    have hs' := lt_of_lt_of_le (half_pos ht) hs.1
    rw [cap,indicator_of_notMem hz]
    simp [G,rate_off hs' hz']
  have hder (z : Plane) (s : ℝ) (hs : s ∈ I) : HasDerivAt (fun a => F a z) (G s z) s :=
    (K_deriv x z (lt_of_lt_of_le (half_pos ht) hs.1)).const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hi hm hF hG
    (Eventually.of_forall hbound) (cap_int x (2*t) D) (Eventually.of_forall hder)).2

theorem avg_lap (hu : Continuous u) (hf : Continuous f) (h : PoissonOn x r u f)
    (hr : 0 < r) (hy : ‖y-x‖ ≤ r/2) (ht : 0 < t) (hs : t ≤ r/4) :
    HasDerivAt (avg u y) ((2*(t:ℂ))⁻¹ * action f primitive y t) t := by
  have H := hp.test ht y
  have hψ := h _ H.1 H.2 (Subset.trans (hp.support ht y) (inner_disk hr hy hs))
  have hi : Integrable (fun z => u z*(-lap (W primitive y t) z)) volume := by
    have hi' : Integrable (fun z => u z * lap (W primitive y t) z) volume :=
      (hu.mul H.laplacian.1.continuous).integrable_of_hasCompactSupport H.laplacian.2.mul_left
    simpa only [Pi.neg_apply,mul_neg] using! hi'.neg
  rw [integral_sub hi (hp.int hf ht y),sub_eq_zero] at hψ
  rw [action,← hψ,← integral_const_mul]
  have e : (∫ z, (2*(t:ℂ))⁻¹ * (u z * -lap (W primitive y t) z)) =
      ∫ z, u z * rate y t z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [lap_formula y z ht]
    ring
  rw [e]
  exact avg_deriv hu y ht

end Helmholtz.Nontrapping.ShellGain.Elliptic.Poisson
end
