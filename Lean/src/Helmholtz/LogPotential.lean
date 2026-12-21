import Helmholtz.CubicTrace

/- Appendix B.1, lines 2877–2895. Recover the real part at every real pole as
a convolution against the locally integrable logarithm. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace Helmholtz.Concentration.Lines
open scoped ContDiff

theorem smooth_jet (l : ℕ) : ContDiff ℝ ∞ (jet l) := by
  induction l with
  | zero =>
    simp only [jet, iteratedDeriv_zero]
    exact Poles.bump.contDiff
  | succ l ih =>
    change ContDiff ℝ ∞ (iteratedDeriv (l+1) (Poles.bump : ℝ → ℝ))
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem jet_derivative (l : ℕ) (t : ℝ) :
    HasDerivAt (jet l) (jet (l+1) t) t := by
  have hd := (contDiff_infty_iff_deriv.mp (smooth_jet l)).1 t
  simpa only [jet, iteratedDeriv_succ] using hd.hasDerivAt

theorem compact_jet (l : ℕ) : HasCompactSupport (jet l) := by
  exact (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).of_isClosed_subset
    (isClosed_tsupport _) ((Poles.jets_supported bump_support l).trans Ioo_subset_Icc_self)

theorem log_local : LocallyIntegrable Real.log volume := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have ha : IntegrableOn Real.log (Icc (-(|A|)) |A|) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le
      (neg_le_self (abs_nonneg A))).mp intervalIntegral.intervalIntegrable_log'
  exact ha.mono_set fun t ht => abs_le.mp ((show |t| ≤ A by
    simpa using hA t ht).trans (le_abs_self A))

def logPotential (l : ℕ) (T : ℝ) : ℝ :=
  ∫ t in (-1:ℝ)..1, jet (l+1) t * Real.log (T-t)

theorem smooth_potential (l : ℕ) : ContDiff ℝ ∞ (logPotential l) := by
  have h : logPotential l =
      convolution (jet (l+1)) Real.log (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext T
    unfold logPotential convolution
    change _ = ∫ t : ℝ, jet (l+1) t * Real.log (T-t)
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro t ht
    by_contra h
    have ht' : t ∉ Ioo (-1:ℝ) 1 := fun ha => h ⟨ha.1,ha.2.le⟩
    exact ht (by simp [jet,Poles.jets_zero bump_support (l+1) ht'])
  rw [h]
  exact (compact_jet (l+1)).contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) (smooth_jet (l+1)) log_local

theorem real_transform (l : ℕ) {w : ℂ} (hw : 0 < w.im) :
    (transform (jet l) w).re =
      ∫ t in (-1:ℝ)..1, jet (l+1) t * Real.log ‖w-(t:ℂ)‖ := by
  have h : 0 < 1*w.im := by simpa using hw
  let V (t : ℝ) := -Complex.log (turn 1 * (w-(t:ℂ)))
  have hv (t : ℝ) : HasDerivAt V (w-(t:ℂ))⁻¹ t := cauchy_primitive h t
  have hu (t : ℝ) : HasDerivAt (fun x => (jet l x:ℂ)) (jet (l+1) t:ℂ) t :=
    (jet_derivative l t).ofReal_comp
  have hv' : Continuous V := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hj := continuous_ofReal.comp (jet_continuous (l+1))
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (-1:ℝ)) (b := 1) (u := fun t => (jet l t:ℂ)) (v := V)
    (u' := fun t => (jet (l+1) t:ℂ)) (v' := fun t => (w-(t:ℂ))⁻¹)
    (fun t _ => hu t) (fun t _ => hv t) (hj.intervalIntegrable _ _)
    ((cauchy_continuous h).intervalIntegrable _ _)
  have hp : jet l 1 = 0 := Poles.jets_zero bump_support l (by simp)
  have hm : jet l (-1) = 0 := Poles.jets_zero bump_support l (by simp)
  rw [hp, hm, ofReal_zero, zero_mul,zero_mul,sub_zero,zero_sub] at he
  have hn : ‖turn 1‖ = 1 := by simp [turn]
  unfold transform
  rw [he, neg_re]
  change -(Complex.reCLM (∫ t in (-1:ℝ)..1, (jet (l+1) t:ℂ)*V t)) = _
  have hprod : Continuous (fun t : ℝ => (jet (l+1) t : ℂ)*V t) := hj.mul hv'
  rw [← Complex.reCLM.intervalIntegral_comp_comm (hprod.intervalIntegrable _ _),
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  change -((jet (l+1) t:ℂ)*V t).re = _
  simp [V,Complex.mul_re,Complex.log_re,norm_mul,hn]

def liftPole (T y : ℝ) : ℂ := (T:ℂ) + (y:ℂ)*I

theorem lift_limit (T : ℝ) : Tendsto (liftPole T) (𝓝[>] (0:ℝ)) (𝓝 (T:ℂ)) := by
  have h : Continuous (liftPole T) := by unfold liftPole; fun_prop
  simpa [liftPole] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem real_trace (l : ℕ) (T : ℝ) :
    Tendsto (fun y => (transform (jet l) (liftPole T y)).re)
      (𝓝[>] (0:ℝ)) (𝓝 (Poles.principal l T)) := by
  by_cases h : 1 < |T|
  · have hn (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : (T:ℂ) ≠ (t:ℂ) := by
      intro he
      have he' := Complex.ofReal_injective he
      rw [he'] at h
      exact not_le.mpr h (abs_le.mpr ht)
    have ht := (transform_holomorphic (jet_continuous l) hn).continuousAt.tendsto.comp (lift_limit T)
    have hr := (continuous_re.tendsto _).comp ht
    simpa only [Function.comp_def,exterior_value,Poles.principal,if_pos h,ofReal_re] using hr
  · have hs : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < 1*(liftPole T y).im := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      simpa [liftPole,mul_im] using (show 0 < y from hy)
    have ht := cauchy_trace l (Or.inl rfl) (le_of_not_gt h) (lift_limit T) hs
    simpa [Function.comp_def,mul_re,mul_im] using (continuous_re.tendsto _).comp ht

theorem lifted_bound {T t y : ℝ} (ht : |t| ≤ 1) (hne : t ≠ T)
    (hy : 0 < y) (hy' : y < 1) :
    |Real.log ‖liftPole T y-(t:ℂ)‖| ≤ |Real.log (T-t)| + |Real.log (|T|+2)| := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hl : |T-t| ≤ ‖liftPole T y-(t:ℂ)‖ := by
    simpa [liftPole,mul_re] using abs_re_le_norm (liftPole T y-(t:ℂ))
  have hu : ‖liftPole T y-(t:ℂ)‖ ≤ |T|+2 := by
    apply (norm_sub_le _ _).trans
    have h : ‖liftPole T y‖ ≤ |T|+|y| := by
      simpa [liftPole, norm_mul] using norm_add_le (T:ℂ) ((y:ℂ)*I)
    rw [Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_pos hy] at h
    linarith
  have h₁ := Real.log_le_log hp hl
  rw [Real.log_abs] at h₁
  have h₂ := Real.log_le_log (hp.trans_le hl) hu
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (T-t)),abs_nonneg (Real.log (|T|+2))]
  · linarith [le_abs_self (Real.log (|T|+2)), abs_nonneg (Real.log (T-t))]

theorem potential_limit (l : ℕ) (T : ℝ) :
    Tendsto (fun y => (transform (jet l) (liftPole T y)).re)
      (𝓝[>] (0:ℝ)) (𝓝 (logPotential l T)) := by
  let U (y t : ℝ) := jet (l+1) t * Real.log ‖liftPole T y-(t:ℂ)‖
  have hy : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < (liftPole T y).im := by
    filter_upwards [self_mem_nhdsWithin] with y h
    simpa [liftPole,mul_im] using (show 0 < y from h)
  have he : (fun y => (transform (jet l) (liftPole T y)).re) =ᶠ[𝓝[>] (0:ℝ)]
      (fun y => ∫ t in (-1:ℝ)..1, U y t) := by
    filter_upwards [hy] with y h using real_transform l h
  refine Tendsto.congr' he.symm ?_
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).exists_bound_of_continuousOn
    (jet_continuous (l+1)).continuousOn
  have hl : IntervalIntegrable (fun t => Real.log (T-t)) volume (-1:ℝ) 1 := by
    have h : IntervalIntegrable Real.log volume (T-(-1)) (T-1) :=
      intervalIntegral.intervalIntegrable_log'
    simpa only [sub_sub_cancel] using h.comp_sub_left T
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ T := by simp [ae_iff]
  unfold logPotential
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := U) (fun t => M*(|Real.log (T-t)| + |Real.log (|T|+2)|)) ?_ ?_
    ((hl.abs.add intervalIntegrable_const).const_mul M) ?_
  · filter_upwards [hy] with y h
    have hc : Continuous (U y) := by
      apply (jet_continuous (l+1)).mul
      exact ((continuous_const.sub continuous_ofReal).norm).log
        (fun t => norm_ne_zero_iff.mpr (off_real (e := 1) (by simpa using h) t))
    exact hc.aestronglyMeasurable
  · have hsmall : ∀ᶠ y in 𝓝[>] (0:ℝ), y < 1 :=
      (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hsmall] with y hp hq
    filter_upwards [hn] with t hne
    intro ht
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    have ht' : t ∈ Icc (-1:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    unfold U
    rw [norm_mul,Real.norm_eq_abs (Real.log _)]
    exact mul_le_mul (hM t ht') (lifted_bound (abs_le.mpr ht') hne hp hq)
      (abs_nonneg _) ((norm_nonneg _).trans (hM t ht'))
  · filter_upwards [hn] with t hne
    intro _
    have h : (T:ℂ)-(t:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
    have hc := (Real.continuousAt_log (norm_ne_zero_iff.mpr h)).tendsto.comp
      (((lift_limit T).sub (tendsto_const_nhds (x := (t:ℂ)))).norm)
    simpa only [U,Function.comp_def,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      Real.log_abs] using (tendsto_const_nhds (x := jet (l+1) t)).mul hc

theorem principal_potential (l : ℕ) : Poles.principal l = logPotential l := by
  funext T
  exact tendsto_nhds_unique (real_trace l T) (potential_limit l T)

theorem smooth_principal (l : ℕ) : ContDiff ℝ ∞ (Poles.principal l) := by
  rw [principal_potential]
  exact smooth_potential l

#print axioms smooth_jet
#print axioms jet_derivative
#print axioms compact_jet
#print axioms log_local
#print axioms smooth_potential
#print axioms real_transform
#print axioms lift_limit
#print axioms real_trace
#print axioms lifted_bound
#print axioms potential_limit
#print axioms principal_potential
#print axioms smooth_principal
end Helmholtz.Concentration.Lines
end
