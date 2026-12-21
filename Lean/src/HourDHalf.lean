import HourDComparison
import ScOffWindow
import ScHalfEquation

/-!
Lemma 4.3. Realize the upper time integral as a bounded operator and
compute all matrix elements against compactly supported L² tests.
The exceptional set in a kernel representative can depend on t.
We therefore use Fubini on scalar matrix elements, never on a choice
of representatives of the L²-valued Bochner integral.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {U : ℝ → Op} {P : Op} {V : Kernel} {«ω» : ℝ → ℝ} {T h E L : ℝ}

theorem cut_identity (U : ℝ → Op) (h E : ℝ) («ω» : ℝ → ℝ) (f : Signal) (t : ℝ) :
    cutDrive U h E «ω» f t = (Complex.I/(h:ℂ)*oscillation h «ω» E t) • U t f := by
  rw [cutDrive,drive,wave,smul_smul,smul_smul,real_damping]
  congr 1
  unfold oscillation rate
  push_cast
  ring

theorem half_operator (hp : ∀ t, ‖U t‖ ≤ 1) (hw : Continuous «ω»)
    (hc : ∀ f, Continuous (fun t => U t (P f))) (h E T : ℝ) :
    ∃ B : Op, ∀ f, B f = halfResolvent U h E T «ω» (P f) := by
  have hi (f : Signal) : IntervalIntegrable (cutDrive U h E «ω» (P f)) volume 0 T := by
    apply Continuous.intervalIntegrable
    change Continuous (fun t => cutDrive U h E «ω» (P f) t)
    simp_rw [cut_identity]
    exact (show Continuous (fun t => Complex.I/(h:ℂ)*oscillation h «ω» E t) by
      unfold oscillation; fun_prop).smul (hc f)
  let A : Signal →ₗ[ℂ] Signal :=
    { toFun := fun f => halfResolvent U h E T «ω» (P f)
      map_add' := by
        intro f g
        simp only [halfResolvent,cutDrive,drive,wave,map_add,smul_add]
        exact intervalIntegral.integral_add (hi f) (hi g)
      map_smul' := by
        intro c f
        change halfResolvent U h E T «ω» (P (c • f)) = c • _
        unfold halfResolvent
        simp_rw [cut_identity,map_smul,smul_comm _ c]
        exact intervalIntegral.integral_smul _ _ }
  obtain ⟨B,hB⟩ := (isCompact_uIcc : IsCompact (uIcc 0 T)).exists_bound_of_continuousOn
    (show Continuous (fun t => Complex.I/(h:ℂ)*oscillation h «ω» E t) by
      unfold oscillation; fun_prop).continuousOn
  refine ⟨A.mkContinuous (B*‖P‖*|T-0|) ?_,fun _ => rfl⟩
  intro f
  have hb (t : ℝ) (ht : t ∈ uIoc 0 T) : ‖cutDrive U h E «ω» (P f) t‖ ≤ B*‖P‖*‖f‖ := by
    rw [cut_identity,norm_smul,mul_assoc]
    have hu := ((U t).le_opNorm (P f)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hp t))
    exact mul_le_mul (hB t (uIoc_subset_uIcc ht)) (hu.trans (P.le_opNorm f))
      (norm_nonneg _) ((norm_nonneg _).trans (hB t (uIoc_subset_uIcc ht)))
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq (by ring)

theorem upper_joint (hw : Continuous «ω») (hs : ∀ t, T ≤ |t| → «ω» t = 0)
    (hc : joint V) (h : ℝ) : joint (upperTime h «ω» V) := by
  let F (p : ℝ × Plane × Plane) (t : ℝ) := timeIntegrand h «ω» V p.1 p.2.1 p.2.2 t
  have hf : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F timeIntegrand
    exact (by fun_prop : Continuous (fun p : (ℝ × Plane × Plane) × ℝ =>
      Complex.exp (((p.2*p.1.1/h:ℝ):ℂ)*Complex.I) * («ω» p.2:ℂ))).mul
      (hc.comp (continuous_snd.prodMk continuous_fst.snd))
  have he (p : ℝ × Plane × Plane) : upperTime h «ω» V p.1 p.2.1 p.2.2 =
      Complex.I/(h:ℂ) * ∫ t in Icc (-T) T, F p t ∂volume.restrict (Ioi 0) := by
    unfold upperTime
    congr 1
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp [F,timeIntegrand,hs t (le_of_not_ge (mt abs_le.mp ht))]
  unfold joint
  simp_rw [he]
  exact continuous_const.mul (continuous_parametric_integral_of_continuous hf isCompact_Icc)

def testDensity (g f : Signal) (p : Pair) := conj (g p.1)*f p.2

theorem tested_action {A : Op} {K : SpatialKernel} (ha : kernelAction A K)
    {g f : Signal}
    (hi : Integrable (fun p : Pair => testDensity g f p * K p.1 p.2)
      ((volume : Measure Plane).prod volume)) :
    inner ℂ g (A f) = ∫ p : Pair, testDensity g f p*K p.1 p.2 ∂volume.prod volume := by
  rw [integral_prod _ hi,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha f] with x hx
  rw [RCLike.inner_apply,hx.2,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  change K x y * f y * conj (g x) = conj (g x)*f y*K x y
  ring

theorem half_matrix (hv : KernelOf V (fun t => (U t).comp P)) (hc : joint V)
    (hb : ∀ t x y, ‖V t x y‖ ≤ L)
    (hw : Continuous «ω») (hs : ∀ t, T ≤ |t| → «ω» t = 0) (ht : 0 ≤ T)
    (hi : ∀ f, Continuous (cutDrive U h E «ω» (P f)))
    {g f : Signal} (hg : Integrable (fun x => g x)) (hf : Integrable (fun x => f x)) :
    Integrable (fun p : Pair => testDensity g f p * upperTime h «ω» V E p.1 p.2)
      ((volume : Measure Plane).prod volume) ∧
    inner ℂ g (halfResolvent U h E T «ω» (P f)) =
      ∫ p : Pair, testDensity g f p*upperTime h «ω» V E p.1 p.2 ∂volume.prod volume := by
  let μ := (volume : Measure Plane).prod (volume : Measure Plane)
  let z := Complex.I/(h:ℂ)
  let ωPos := (Ioi (0:ℝ)).indicator «ω»
  let F (t : ℝ) (p : Pair) := oscillation h ωPos E t * (testDensity g f p * V t p.1 p.2)
  have hm : Measurable (testDensity g f) :=
    (Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  have hd : Integrable (testDensity g f) μ := (Complex.conjCLE.toContinuousLinearMap.integrable_comp hg).mul_prod hf
  have hω : Integrable ωPos := by
    apply Integrable.indicator _ measurableSet_Ioi
    apply hw.integrable_of_hasCompactSupport
    exact (isCompact_Icc : IsCompact (Icc (-T) T)).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (fun t h =>
        abs_le.mp (le_of_not_gt (fun ha => h (hs _ ha.le)))) isClosed_Icc)
  have hF : Integrable (Function.uncurry F) (volume.prod μ) :=
    pair_time_integrable hd hm hω (hw.measurable.indicator measurableSet_Ioi)
      hc.measurable (Eventually.of_forall fun p t _ => hb t p.1 p.2) h E
  have he (p : Pair) : testDensity g f p * upperTime h «ω» V E p.1 p.2 =
      z * ∫ t, F t p := by
    rw [upperTime,← integral_indicator measurableSet_Ioi,mul_left_comm,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    by_cases h : t ∈ Ioi (0:ℝ)
    · simp only [indicator_of_mem h,F,ωPos,oscillation,timeIntegrand]
      ring
    simp [h,F,ωPos,oscillation]
  simp_rw [he]
  refine ⟨hF.integral_prod_right.const_mul z,?_⟩
  have htst (t : ℝ) : inner ℂ g (U t (P f)) =
      ∫ p : Pair, testDensity g f p * V t p.1 p.2 ∂μ := by
    apply tested_action (hv t)
    have hV : Measurable (fun p : Pair => V t p.1 p.2) :=
      hc.measurable.comp (measurable_const.prodMk measurable_id)
    refine (hd.norm.mul_const L).mono' (hm.mul hV).aestronglyMeasurable ?_
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb t _ _) (norm_nonneg _)
  rw [integral_const_mul,← integral_integral_swap hF,halfResolvent,
    intervalIntegral.integral_of_le ht,← integral_inner ((hi f).intervalIntegrable 0 T).1,
    ← integral_indicator measurableSet_Ioc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [show F t = fun p => oscillation h ωPos E t*(testDensity g f p*V t p.1 p.2) by rfl,
    integral_const_mul,← htst]
  simp only [cut_identity,inner_smul_right]
  by_cases h₁ : 0 < t
  · simp only [oscillation,show ωPos t = «ω» t from indicator_of_mem h₁ _]
    by_cases h₂ : t ≤ T
    · rw [indicator_of_mem (show t ∈ Ioc 0 T from ⟨h₁,h₂⟩),mul_assoc]
    simp [oscillation,hs t (by linarith [le_abs_self t]),h₂]
  · simp [ωPos,oscillation,h₁,show t ∉ Ioi (0:ℝ) from h₁]

#print axioms half_operator
#print axioms upper_joint
#print axioms half_matrix
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
