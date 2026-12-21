import WeightedPlane

/-!
Lemma 3.1, lines 594–613. The wave operator is the actual zero extension
of z+Pu in time, and J is the velocity at zero. The test space records
only the derivatives used before transposition. There is no derivative
assumption on the resulting space-time L² vector.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace Helmholtz.WaveWindow.FirstWave.PlanarTests

variable {n : Point → ℝ}

abbrev Curves := (ℝ → Sample) × (ℝ → Space) × (ℝ → Space) × (ℝ → Gradient)
abbrev SpaceTime := Lp (α := ℝ) Space 2

def Admissible (hn : Continuous n) (hpos : ∀ x, 0 < n x) (T : ℝ)
    (u : ℝ → Sample) (v z : ℝ → Space) (p : ℝ → Gradient) : Prop :=
  ContinuousOn (fun t => value hn (u t)) (Icc (-T) 0) ∧
  ContinuousOn v (Icc (-T) 0) ∧ ContinuousOn z (Icc (-T) 0) ∧
  ContinuousOn (fun t => operator hn hpos (u t)) (Icc (-T) 0) ∧
  ContinuousOn (fun t => gradient (u t)) (Icc (-T) 0) ∧
  (∀ t ∈ Ioo (-T) 0, HasDerivAt (fun s => value hn (u s)) (v t) t) ∧
  (∀ t ∈ Ioo (-T) 0, HasDerivAt v (z t) t) ∧
  (∀ t ∈ Ioo (-T) 0, HasDerivAt (fun s => gradient (u s)) (p t) t)

section Linear
variable {hn : Continuous n} {hpos : ∀ x, 0 < n x} {T : ℝ}
    {u u' : ℝ → Sample} {v v' z z' : ℝ → Space} {p p' : ℝ → Gradient}

theorem admissible_add (h : Admissible hn hpos T u v z p)
    (h' : Admissible hn hpos T u' v' z' p') :
    Admissible hn hpos T (u+u') (v+v') (z+z') (p+p') := by
  obtain ⟨a,b,c,d,e,f,g,i⟩ := h
  obtain ⟨a',b',c',d',e',f',g',i'⟩ := h'
  simp only [Admissible, Pi.add_apply, map_add]
  exact ⟨a.add a', b.add b', c.add c', d.add d', e.add e',
    fun t ht => (f t ht).add (f' t ht), fun t ht => (g t ht).add (g' t ht),
    fun t ht => (i t ht).add (i' t ht)⟩

theorem admissible_smul (h : Admissible hn hpos T u v z p) (r : ℂ) :
    Admissible hn hpos T (r • u) (r • v) (r • z) (r • p) := by
  obtain ⟨a,b,c,d,e,f,g,i⟩ := h
  simp only [Admissible, Pi.smul_apply, map_smul]
  exact ⟨(continuousOn_const (c := r)).smul a, (continuousOn_const (c := r)).smul b, (continuousOn_const (c := r)).smul c,
    (continuousOn_const (c := r)).smul d, (continuousOn_const (c := r)).smul e,
    fun t ht => (f t ht).const_smul r, fun t ht => (g t ht).const_smul r,
    fun t ht => (i t ht).const_smul r⟩

theorem admissible_zero (hn : Continuous n) (hpos : ∀ x, 0 < n x) (T : ℝ) :
    Admissible hn hpos T 0 0 0 0 := by
  simp only [Admissible, Pi.zero_apply, map_zero]
  exact ⟨continuousOn_const, continuousOn_const, continuousOn_const,
    continuousOn_const, continuousOn_const, fun t _ => hasDerivAt_const t _,
    fun t _ => hasDerivAt_const t _, fun t _ => hasDerivAt_const t _⟩

end Linear

def testCurves (hn : Continuous n) (hpos : ∀ x, 0 < n x) (T : ℝ) :
    Submodule ℂ Curves where
  carrier := {q | Admissible hn hpos T q.1 q.2.1 q.2.2.1 q.2.2.2}
  zero_mem' := admissible_zero hn hpos T
  add_mem' := by
    intro u v hu hv
    change Admissible hn hpos T u.1 u.2.1 u.2.2.1 u.2.2.2 at hu
    change Admissible hn hpos T v.1 v.2.1 v.2.2.1 v.2.2.2 at hv
    exact admissible_add hu hv
  smul_mem' := by
    intro r u hu
    change Admissible hn hpos T u.1 u.2.1 u.2.2.1 u.2.2.2 at hu
    exact admissible_smul hu r

abbrev Trial (hn : Continuous n) (hpos : ∀ x, 0 < n x) (T : ℝ) := ↥(testCurves hn hpos T)

section Operators
variable {hn : Continuous n} {hpos : ∀ x, 0 < n x} {T : ℝ}

theorem trial_mem (q : Trial hn hpos T) :
    Admissible hn hpos T q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2 := q.property

def forcing (q : Trial hn hpos T) (t : ℝ) : Space :=
  q.val.2.2.1 t + operator hn hpos (q.val.1 t)

theorem forcing_cont (q : Trial hn hpos T) :
    ContinuousOn (forcing q) (Icc (-T) 0) := by
  obtain ⟨_, _, hz, hP, _⟩ := trial_mem q
  exact hz.add hP

def whole (q : Trial hn hpos T) := (Ioc (-T) 0).indicator (forcing q)

theorem whole_mem (q : Trial hn hpos T) : MemLp (whole q) 2 volume :=
  (TimeRepresentative.zero_extension (forcing_cont q)).2

theorem whole_add (q r : Trial hn hpos T) : whole (q+r) = whole q + whole r := by
  funext t
  by_cases ht : t ∈ Ioc (-T) 0
  · rw [whole, Pi.add_apply, whole, whole, Set.indicator_of_mem ht,
      Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    change (q.val.2.2.1 t + r.val.2.2.1 t) +
      operator hn hpos (q.val.1 t + r.val.1 t) = forcing q t + forcing r t
    rw [map_add, forcing, forcing]
    abel
  · simp [whole, ht]

theorem whole_smul (c : ℂ) (q : Trial hn hpos T) : whole (c • q) = c • whole q := by
  funext t
  by_cases ht : t ∈ Ioc (-T) 0
  · rw [whole, Pi.smul_apply, whole, Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    change c • q.val.2.2.1 t + operator hn hpos (c • q.val.1 t) = c • forcing q t
    rw [map_smul, forcing, smul_add]
  · simp [whole, ht]

set_option maxHeartbeats 800000 in
def waveOperator (hn : Continuous n) (hpos : ∀ x, 0 < n x) (T : ℝ) :
    Trial hn hpos T →ₗ[ℂ] SpaceTime where
  toFun := fun q => (whole_mem q).toLp _
  map_add' := by
    intro q r
    apply Lp.ext
    filter_upwards [(whole_mem (q+r)).coeFn_toLp, Lp.coeFn_add ((whole_mem q).toLp _)
      ((whole_mem r).toLp _), (whole_mem q).coeFn_toLp, (whole_mem r).coeFn_toLp]
      with t ht h₁ h₂ h₃
    rw [ht, h₁, Pi.add_apply, h₂, h₃, whole_add, Pi.add_apply]
  map_smul' := by
    intro c q
    apply Lp.ext
    filter_upwards [(whole_mem (c • q)).coeFn_toLp,
      Lp.coeFn_smul c ((whole_mem q).toLp _), (whole_mem q).coeFn_toLp] with t ht h₁ h₂
    rw [RingHom.id_apply, ht, h₁, Pi.smul_apply, h₂, whole_smul, Pi.smul_apply]

def traceVelocity (hn : Continuous n) (hpos : ∀ x, 0 < n x) (T : ℝ) :
    Trial hn hpos T →ₗ[ℂ] Space where
  toFun := fun q => q.val.2.1 0
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem wave_ae (q : Trial hn hpos T) :
    (fun t => waveOperator hn hpos T q t) =ᵐ[volume] whole q :=
  (whole_mem q).coeFn_toLp

theorem wave_norm (ht : 0 ≤ T) (q : Trial hn hpos T) :
    ‖waveOperator hn hpos T q‖^2 = ∫ t in (-T)..0, ‖forcing q t‖^2 := by
  rw [l2_mass, intervalIntegral.integral_of_le (neg_nonpos.mpr ht),
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [wave_ae q] with t h
  rw [h]
  by_cases ht' : t ∈ Ioc (-T) 0 <;> simp [whole, ht']

theorem wave_pair (q : Trial hn hpos T) (p : SpaceTime) :
    inner ℂ (waveOperator hn hpos T q) p =
      ∫ t in Ioc (-T) 0, inner ℂ (forcing q t) (p t) := by
  rw [L2.inner_def, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [wave_ae q] with t ht
  rw [ht]
  by_cases h : t ∈ Ioc (-T) 0 <;> simp [whole, h]
end Operators

/-- C. The velocity trace estimate is now relative to the norm of an
actual space-time L² map on a linear space of test curves. -/
theorem trace_bound {B R T : ℝ} (hR : 0 ≤ R)
    (hn : Continuous n) (hpos : ∀ x, 0 < n x) (hb : ∀ x, n x ≤ B)
    (res : ∀ k : ℝ, SpatialGraph.cutoff (spatialLength B) ≤ k → ∀ f : Sample,
      k^2 * (∫ x, ‖f.val x‖^2) ≤ R^2 * ∫ x, ‖source n k f x‖^2)
    (hT : observationTime B R ≤ T) (q : Trial hn hpos T) :
    ‖traceVelocity hn hpos T q‖ ≤ Real.sqrt (6*T) * ‖waveOperator hn hpos T q‖ := by
  have ht := (duration_spec (spatialLength B)
    (SpatialGraph.graphCost (spatialLength B) (B*R)) T hT).1
  have hm := (wave_norm (zero_le_one.trans ht) q).symm.le
  obtain ⟨hu, hv, hz, hP, hp, du, dv, dp⟩ := trial_mem q
  have hB := (hpos 0).le.trans (hb 0)
  exact (SpatialGraph.terminal (length_nonneg B) (mul_nonneg hB hR) (poincare hn hpos hb)
    (green hn hpos) (high_weighted hR hn hpos hb res) hT (norm_nonneg _)
    q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2 hu hv hz hP hp du dv dp hm).1

private theorem terminal_pair {D : Type} [AddCommGroup D] [Module ℂ D]
    (W : D →ₗ[ℂ] SpaceTime) (J : D →ₗ[ℂ] Space) (H : Space)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ q, ‖J q‖ ≤ C * ‖W q‖) :
    ∃ p : SpaceTime, ‖p‖ ≤ C * ‖H‖ ∧ ∀ q, inner ℂ (W q) p = inner ℂ (J q) H := by
  obtain ⟨p,hp,he⟩ := Helmholtz.Continuation.terminal_representation W J H hc hb
  refine ⟨p,hp,fun q => ?_⟩
  simpa only [inner_conj_symm] using congrArg (fun z : ℂ => conj z) (he q)

set_option maxHeartbeats 2000000 in
/-- C. The inner product order is chosen to make the final equation
linear in p. This step retains the conjugate in the time test. -/
theorem transpose_wave {B R T : ℝ} (hR : 0 ≤ R)
    (hn : Continuous n) (hpos : ∀ x, 0 < n x) (hb : ∀ x, n x ≤ B)
    (res : ∀ k : ℝ, SpatialGraph.cutoff (spatialLength B) ≤ k → ∀ f : Sample,
      k^2 * (∫ x, ‖f.val x‖^2) ≤ R^2 * ∫ x, ‖source n k f x‖^2)
    (hT : observationTime B R ≤ T) (H : Space) :
    ∃ p : SpaceTime, ‖p‖ ≤ Real.sqrt (6*T) * ‖H‖ ∧
      ∀ q : Trial hn hpos T, (∫ t in Ioc (-T) 0, inner ℂ (forcing q t) (p t)) =
        inner ℂ (traceVelocity hn hpos T q) H := by
  obtain ⟨p, hp, he⟩ := terminal_pair (D := Trial hn hpos T)
    (waveOperator hn hpos T) (traceVelocity hn hpos T) H
    (Real.sqrt_nonneg (6*T)) (by intro q; exact trace_bound hR hn hpos hb res hT q)
  refine ⟨p, hp, ?_⟩
  intro q
  exact (wave_pair q p).symm.trans (he q)

/-- C. The time representative is in L¹ on the true time window.
The length loss is exactly √T and no endpoint values of p are used. -/
theorem time_slice {T : ℝ} (ht : 0 ≤ T) (p : SpaceTime) :
    IntegrableOn (fun t => p t) (Ioc (-T) 0) ∧
      (∫ t in Ioc (-T) 0, ‖p t‖) ≤ Real.sqrt T * ‖p‖ := by
  let d := (Ioc (-T) 0).indicator (fun _ : ℝ => (1:ℝ))
  have hd : MemLp d 2 volume :=
    (TimeRepresentative.zero_extension
      (show ContinuousOn (fun _ : ℝ => (1:ℝ)) (Icc (-T) 0) from continuousOn_const)).2
  have he : (fun t => d t • p t) = (Ioc (-T) 0).indicator (fun t => p t) := by
    funext t
    by_cases h : t ∈ Ioc (-T) 0 <;> simp [d, h]
  have hi : Integrable (fun t => d t • p t) :=
    memLp_one_iff_integrable.mp ((Lp.memLp p).smul hd)
  rw [he, integrable_indicator_iff measurableSet_Ioc] at hi
  refine ⟨hi, ?_⟩
  let u := hd.toLp d
  have hv := (Lp.memLp p).norm
  let v := hv.toLp (fun t => ‖p t‖)
  have hu : ‖u‖^2 = T := by
    calc
      _ = ∫ t in Ioc (-T) 0, (1:ℝ) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator measurableSet_Ioc]
        apply integral_congr_ae
        filter_upwards [hd.coeFn_toLp] with t ht'
        simp only [Real.inner_apply, u, ht']
        by_cases h : t ∈ Ioc (-T) 0 <;> simp [d, h]
      _ = _ := by
        rw [← intervalIntegral.integral_of_le (neg_nonpos.mpr ht),
          intervalIntegral.integral_const, smul_eq_mul]
        ring
  have hv' : ‖v‖^2 = ‖p‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, l2_mass p]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with t ht'
    simp only [v, Real.inner_apply, ht', sq]
  have hu' : ‖u‖ = Real.sqrt T := by rw [← hu, Real.sqrt_sq (norm_nonneg _)]
  have hv'' : ‖v‖ = ‖p‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hv'
  have pair : (∫ t in Ioc (-T) 0, ‖p t‖) = inner ℝ u v := by
    rw [L2.inner_def, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp, hv.coeFn_toLp] with t ht' ht''
    simp only [Real.inner_apply, u, v, ht', ht'']
    by_cases h : t ∈ Ioc (-T) 0 <;> simp [d, h]
  rw [pair, ← hu', ← hv'']
  exact real_inner_le_norm u v

#print axioms admissible_add
#print axioms admissible_smul
#print axioms admissible_zero
#print axioms trial_mem
#print axioms forcing_cont
#print axioms whole_mem
#print axioms whole_add
#print axioms whole_smul
#print axioms wave_ae
#print axioms wave_norm
#print axioms wave_pair
#print axioms trace_bound
#print axioms transpose_wave
#print axioms time_slice

end Helmholtz.WaveWindow.FirstWave.PlanarTests
end
