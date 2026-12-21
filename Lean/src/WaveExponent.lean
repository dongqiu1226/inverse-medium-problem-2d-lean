import WaveTranspose

/-!
Lemma 3.1, lines 608–623. The exponential test belongs to the actual
space of test curves, including its spatial gradient and both time
derivatives. The Fourier–Laplace transform is taken only on the finite
time interval. Complex conjugation in the first argument fixes the sign
of the residual.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace Helmholtz.WaveWindow.FirstWave.PlanarTests

variable {n : Point → ℝ}

def tone (w : ℂ) (t : ℝ) := Complex.exp (w * (t : ℂ))

theorem tone_deriv (w : ℂ) (t : ℝ) :
    HasDerivAt (tone w) (w * tone w t) t := by
  have hd := ((hasDerivAt_id' t).ofReal_comp.const_mul w).cexp
  simpa only [tone, Complex.ofReal_one, mul_one, mul_comm] using! hd

theorem tone_cont (w : ℂ) : Continuous (tone w) := by unfold tone; fun_prop

theorem exponential_mem (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (T : ℝ) (w : ℂ) (f : Sample) :
    Admissible hn hpos T (fun t => tone w t • f)
      (fun t => (w * tone w t) • value hn f)
      (fun t => (w * (w * tone w t)) • value hn f)
      (fun t => (w * tone w t) • gradient f) := by
  simp only [Admissible, map_smul]
  have hc : Continuous (fun t => w * tone w t) := continuous_const.mul (tone_cont w)
  have hd : Continuous (fun t => w * (w * tone w t)) := continuous_const.mul hc
  refine ⟨((tone_cont w).smul continuous_const).continuousOn,
    (hc.smul continuous_const).continuousOn, (hd.smul continuous_const).continuousOn,
    ((tone_cont w).smul continuous_const).continuousOn,
    ((tone_cont w).smul continuous_const).continuousOn, ?_, ?_, ?_⟩
  · exact fun t _ => (tone_deriv w t).smul_const _
  · exact fun t _ => ((tone_deriv w t).const_mul w).smul_const _
  · exact fun t _ => (tone_deriv w t).smul_const _

def exponential (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (T : ℝ) (w : ℂ) (f : Sample) : Trial hn hpos T :=
  ⟨(fun t => tone w t • f, fun t => (w * tone w t) • value hn f,
    fun t => (w * (w * tone w t)) • value hn f,
    fun t => (w * tone w t) • gradient f), exponential_mem hn hpos T w f⟩

theorem forcing_exponential (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (T : ℝ) (w : ℂ) (f : Sample) (t : ℝ) :
    forcing (exponential hn hpos T w f) t =
      tone w t • (operator hn hpos f + w^2 • value hn f) := by
  change (w * (w * tone w t)) • value hn f + operator hn hpos (tone w t • f) = _
  rw [map_smul, smul_add, smul_smul, show w * (w * tone w t) = tone w t * w^2 by ring,
    add_comm]

theorem trace_exponential (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (T : ℝ) (w : ℂ) (f : Sample) :
    traceVelocity hn hpos T (exponential hn hpos T w f) = w • value hn f := by
  change (w * tone w 0) • value hn f = _
  simp [tone]

def kernel (z : ℂ) (t : ℝ) := Complex.exp (z * (Complex.I * (t : ℂ)))

def transform (T : ℝ) (p : SpaceTime) (z : ℂ) :=
  ∫ t in Ioc (-T) 0, kernel z t • p t

theorem conjugate_tone (z : ℂ) (t : ℝ) :
    conj (tone (conj (z * Complex.I)) t) = kernel z t := by
  rw [tone, ← Complex.exp_conj, map_mul, starRingEnd_self_apply, Complex.conj_ofReal, mul_assoc]
  rfl

theorem kernel_bound {T t : ℝ} (ht : t ∈ Ioc (-T) 0) (z : ℂ) :
    ‖kernel z t‖ ≤ Real.exp (T * |z.im|) := by
  have h : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2.trans (by linarith [ht.1, ht.2])⟩
  rw [kernel, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hu := (neg_le_abs (t * z.im)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _) :
      |t * z.im| ≤ T * |z.im|)
  simp [Complex.mul_re, Complex.mul_im]
  <;> linarith only [hu]

theorem transformed_integrable {T : ℝ} (ht : 0 ≤ T) (p : SpaceTime) (z : ℂ) :
    IntegrableOn (fun t => kernel z t • p t) (Ioc (-T) 0) := by
  have hi := (time_slice ht p).1
  have hc : Continuous (kernel z) := by unfold kernel; fun_prop
  refine (hi.norm.const_mul (Real.exp (T * |z.im|))).mono'
    (hc.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (kernel_bound h z) (norm_nonneg _)

theorem transform_bound {T : ℝ} (ht : 0 ≤ T) (p : SpaceTime) (z : ℂ) :
    ‖transform T p z‖ ≤ Real.exp (T * |z.im|) * (Real.sqrt T * ‖p‖) := by
  obtain ⟨hi, hb⟩ := time_slice ht p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  rw [← integral_const_mul]
  unfold transform
  apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (kernel_bound h z) (norm_nonneg _)

/-- C. Only values in a unit neighborhood of z₀ enter the majorant. -/
theorem transform_entire {T : ℝ} (ht : 0 ≤ T) (p : SpaceTime) :
    Differentiable ℂ (transform T p) := by
  intro z₀
  let μ := volume.restrict (Ioc (-T) 0)
  let F := fun (z : ℂ) (t : ℝ) => kernel z t • p t
  let F' := fun (z : ℂ) (t : ℝ) => (kernel z t * (Complex.I * (t : ℂ))) • p t
  let c := Real.exp (T * (‖z₀‖+1)) * T
  have hi : Integrable (fun t => p t) μ := (time_slice ht p).1
  have hc : Continuous (fun t => kernel z₀ t * (Complex.I * (t : ℂ))) := by
    unfold kernel
    fun_prop
  have hd : HasDerivAt (transform T p) (∫ t, F' z₀ t ∂μ) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := z₀) (μ := μ) (s := Metric.ball z₀ 1)
      (bound := fun t => c * ‖p t‖) (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Eventually.of_forall fun z => (transformed_integrable ht p z).aestronglyMeasurable)
      (transformed_integrable ht p z₀) (hc.aestronglyMeasurable.smul hi.aestronglyMeasurable)
      ?_ (hi.norm.const_mul c) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
      intro z hz
      have hnorm : ‖z‖ ≤ ‖z₀‖+1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        linarith [norm_sub_norm_le z z₀]
      have hk := (kernel_bound ht' z).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans hnorm) ht))
      have habs : |t| ≤ T := abs_le.mpr ⟨ht'.1.le, ht'.2.trans ht⟩
      unfold F'
      rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hk habs (abs_nonneg t) (Real.exp_pos _).le) (norm_nonneg _)
    · filter_upwards with t
      intro z _
      have h := (((hasDerivAt_id' z).mul_const (Complex.I * (t : ℂ))).cexp).smul_const (p t)
      simpa only [F, F', kernel, one_mul] using h
  exact hd.differentiableAt

/-- C. Pair against the conjugate exponential. The identity is linear
in the unknown and has the prescribed sign +iz on the right. -/
theorem weak_transform {T : ℝ} (ht : 0 ≤ T)
    (hn : Continuous n) (hpos : ∀ x, 0 < n x) (H : Space) (p : SpaceTime)
    (pair : ∀ q : Trial hn hpos T,
      (∫ t in Ioc (-T) 0, inner ℂ (forcing q t) (p t)) =
        inner ℂ (traceVelocity hn hpos T q) H)
    (z : ℂ) (f : Sample) :
    inner ℂ (operator hn hpos f) (transform T p z) -
      z^2 * inner ℂ (value hn f) (transform T p z) =
      Complex.I * z * inner ℂ (value hn f) H := by
  let w := conj (z * Complex.I)
  let g := operator hn hpos f + w^2 • value hn f
  have he : inner ℂ g (transform T p z) =
      ∫ t in Ioc (-T) 0, inner ℂ (forcing (exponential hn hpos T w f) t) (p t) := by
    change (innerSL ℂ g) (∫ t in Ioc (-T) 0, kernel z t • p t) = _
    rw [← (innerSL ℂ g).integral_comp_comm (transformed_integrable ht p z)]
    apply integral_congr_ae
    filter_upwards with t
    rw [forcing_exponential]
    change inner ℂ g (kernel z t • p t) = inner ℂ (tone w t • g) (p t)
    rw [inner_smul_right, inner_smul_left, show conj (tone w t) = kernel z t from conjugate_tone z t]
  have hw : conj w = z * Complex.I := starRingEnd_self_apply _
  have hw₂ : conj (w^2) = -(z^2) := by rw [map_pow, hw, mul_pow, Complex.I_sq, mul_neg_one]
  rw [pair, trace_exponential, inner_smul_left, hw] at he
  unfold g at he
  rw [inner_add_left, inner_smul_left, hw₂] at he
  linear_combination he

def corrected (T : ℝ) (H : Space) (p : SpaceTime) (z : ℂ) :=
  H - (Complex.I * z) • transform T p z

def timeCost (T : ℝ) := 1 + Real.sqrt T * Real.sqrt (6*T)

theorem corrected_bound {T : ℝ} (ht : 0 ≤ T) (H : Space) (p : SpaceTime)
    (hp : ‖p‖ ≤ Real.sqrt (6*T) * ‖H‖) (z : ℂ) :
    ‖corrected T H p z‖ ≤ timeCost T * (1+‖z‖) * Real.exp (T*|z.im|) * ‖H‖ := by
  let E := Real.exp (T*|z.im|)
  let M := Real.sqrt T * Real.sqrt (6*T)
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr (mul_nonneg ht (abs_nonneg _))
  have hm : 0 ≤ M := by unfold M; positivity
  have h₁ : ‖transform T p z‖ ≤ E * (M * ‖H‖) := by
    refine (transform_bound ht p z).trans ?_
    unfold E M
    rw [mul_assoc (Real.sqrt T)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have h₂ : 1 + ‖z‖ * (E*M) ≤ (1 + M) * (1+‖z‖) * E := by
    have he' := zero_le_one.trans he
    linarith only [he, mul_nonneg he' hm, mul_nonneg (norm_nonneg z) he']
  unfold corrected
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul]
  calc
    _ ≤ ‖H‖ + ‖z‖ * (E * (M * ‖H‖)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    _ = (1 + ‖z‖ * (E*M)) * ‖H‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)

/-- C. Starting from one scalar positive-frequency spatial bound and a
weakly harmonic datum, produce an entire Hilbert-valued solution. The
output uses the same medium as the unweighted residual estimate. -/
theorem weighted_entire {B R T : ℝ} (hR : 0 ≤ R)
    (hn : Continuous n) (hpos : ∀ x, 0 < n x) (hb : ∀ x, n x ≤ B)
    (res : ∀ k : ℝ, SpatialGraph.cutoff (spatialLength B) ≤ k → ∀ f : Sample,
      k^2 * (∫ x, ‖f.val x‖^2) ≤ R^2 * ∫ x, ‖source n k f x‖^2)
    (hT : observationTime B R ≤ T) (H : Space)
    (harm : ∀ f : Sample, inner ℂ (operator hn hpos f) H = 0) :
    ∃ U : ℂ → Space, Differentiable ℂ U ∧ U 0 = H ∧
      (∀ z : ℂ, ∀ f : Sample, inner ℂ (operator hn hpos f) (U z) =
        z^2 * inner ℂ (value hn f) (U z)) ∧
      ∀ z, ‖U z‖ ≤ timeCost T * (1+‖z‖) * Real.exp (T*|z.im|) * ‖H‖ := by
  have ht : 0 ≤ T := zero_le_one.trans (duration_spec (spatialLength B)
    (SpatialGraph.graphCost (spatialLength B) (B*R)) T hT).1
  obtain ⟨p,hp,pair⟩ := transpose_wave hR hn hpos hb res hT H
  refine ⟨corrected T H p, ?_, by simp [corrected], ?_, corrected_bound ht H p hp⟩
  · have hd := transform_entire ht p
    unfold corrected
    fun_prop
  · intro z f
    have h := weak_transform ht hn hpos H p pair z f
    unfold corrected
    rw [inner_sub_right, inner_sub_right, harm f, inner_smul_right, inner_smul_right]
    linear_combination -(Complex.I*z) * h -
      (z^2 * inner ℂ (value hn f) H) * Complex.I_sq

#print axioms tone_deriv
#print axioms tone_cont
#print axioms exponential_mem
#print axioms forcing_exponential
#print axioms trace_exponential
#print axioms conjugate_tone
#print axioms kernel_bound
#print axioms transformed_integrable
#print axioms transform_bound
#print axioms transform_entire
#print axioms weak_transform
#print axioms corrected_bound
#print axioms weighted_entire

end Helmholtz.WaveWindow.FirstWave.PlanarTests
end
