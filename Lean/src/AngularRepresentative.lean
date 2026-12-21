import AngularDensities

/-!
# Pointwise representatives of the fixed-density columns

Class C, Lemma 5.8. The plane wave is used before integration over the
incident directions. The column identity follows by duality and Fubini.
No point evaluation functional on L² is invoked.
-/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Helmholtz.Optimality.AngularParity

instance arcFinite : IsFiniteMeasure arc where
  measure_univ_lt_top := by
    rw [arc,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top

theorem incident_arc (k : ℝ) (p : ℂ) (j : ℤ) :
    incident k p j = ∫ t, oscillation k p j t ∂arc := by
  rw [incident,intervalIntegral.integral_of_le (by positivity)] <;> rfl

theorem incident_continuous (k : ℝ) (j : ℤ) : Continuous (fun p => incident k p j) := by
  simp only [incident_arc]
  apply continuous_of_dominated (bound := fun _ => (1:ℝ))
  · exact fun p => (oscillation_continuous k p j).aestronglyMeasurable
  · exact fun p => Filter.Eventually.of_forall (fun t => (turn_unit _).le)
  · exact integrable_const _
  · filter_upwards with t
    unfold oscillation ray turn
    fun_prop

theorem column_value (k : ℝ) (p : ℂ) (j : ℤ) (t : ℝ) :
    angular j t * turn (k*ray p t) = oscillation k p j t := by
  rw [angular,← turn_add,add_comm,oscillation]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem incident_mem {p : X → ℂ} (hp : Measurable p) (k : ℝ) (j : ℤ) :
    MemLp (fun x => incident k (p x) j) 2 μ :=
  MemLp.of_bound ((incident_continuous k j).measurable.comp hp).aestronglyMeasurable
    (2*Real.pi) (Filter.Eventually.of_forall (fun x => incident_bound k (p x) j))

/-- An L² test function is L¹ on the support disk. -/
theorem test_integrability {p : X → ℂ} (hp : Measurable p) (k : ℝ) (j : ℤ)
    (g : X → ℂ) (hm : Measurable g) (hg : Integrable g μ) :
    Integrable (fun z : ℝ × X => inner ℂ (g z.2) (oscillation k (p z.2) j z.1))
      (arc.prod μ) := by
  have hi : Integrable (fun z : ℝ × X => ‖g z.2‖) (arc.prod μ) := by
    have hc : Measurable (fun z : ℝ × X => ‖g z.2‖) := hm.norm.comp measurable_snd
    rw [integrable_prod_iff hc.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall (fun _ => hg.norm),integrable_const (∫ y, ‖‖g y‖‖ ∂μ)⟩
  have hc : Measurable (fun z : ℝ × X => oscillation k (p z.2) j z.1) := by
    unfold oscillation ray turn
    fun_prop
  refine hi.mono' ((hm.comp measurable_snd).inner hc).aestronglyMeasurable ?_
  filter_upwards with z
  exact (norm_inner_le_norm _ _).trans (by rw [oscillation,turn_unit,mul_one])

theorem test_column {p : X → ℂ} (hp : Measurable p) (k : ℝ) (j : ℤ)
    {f : ℝ → Field μ} (hf : Integrable f arc)
    (hplane : ∀ᵐ t ∂arc, ∀ᵐ x ∂μ, f t x = turn (k*ray (p x) t))
    (v : Field μ) :
    inner ℂ v (column f j) =
      ∫ x, inner ℂ (v x) (incident k (p x) j) ∂μ := by
  let g := (Lp.aestronglyMeasurable v).mk v
  have hg : Measurable g := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have hv : (fun x => v x) =ᵐ[μ] g := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hi : Integrable g μ := ((Lp.memLp v).integrable (by norm_num)).congr hv
  have hF := test_integrability hp k j g hg hi
  rw [column,← integrate_inner_right v (columns_of_integrable hf j)]
  calc
    _ = ∫ t, (∫ x, inner ℂ (g x) (oscillation k (p x) j t) ∂μ) ∂arc := by
      apply integral_congr_ae
      filter_upwards [hplane] with t ht
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht,hv,Lp.coeFn_smul (angular j t) (f t)] with x hx he hs
      rw [he,hs]
      change inner ℂ (g x) (angular j t * f t x) = _
      rw [hx,column_value]
    _ = ∫ x, (∫ t, inner ℂ (g x) (oscillation k (p x) j t) ∂arc) ∂μ :=
      integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      have hosc : Integrable (oscillation k (p x) j) arc := by
        refine (integrable_const (1:ℝ)).mono'
          (oscillation_continuous _ _ _).aestronglyMeasurable ?_
        filter_upwards with t
        exact (turn_unit _).le
      rw [hx,incident_arc,integrate_inner_right (g x) hosc]

theorem incident_column {p : X → ℂ} (hp : Measurable p) (k : ℝ)
    {f : ℝ → Field μ} (hf : Integrable f arc)
    (hplane : ∀ᵐ t ∂arc, ∀ᵐ x ∂μ, f t x = turn (k*ray (p x) t))
    (j : ℤ) : ∀ᵐ x ∂μ, column f j x = incident k (p x) j := by
  let w : Field μ := (incident_mem hp k j).toLp (fun x => incident k (p x) j)
  have hw : ∀ᵐ x ∂μ, w x = incident k (p x) j := (incident_mem hp k j).coeFn_toLp
  have he (v : Field μ) : inner ℂ v (column f j) = inner ℂ v w := by
    rw [test_column hp k j hf hplane,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx]
  have hh : inner ℂ (column f j - w) (column f j - w) = 0 := by
    rw [inner_sub_right,he,sub_self]
  have heq : column f j = w := sub_eq_zero.mp (inner_self_eq_zero.mp hh)
  rw [heq]
  exact hw

theorem turn_lipschitz (s t : ℝ) : ‖turn s - turn t‖ ≤ |s-t| := by
  let b := (s-t)/2
  have he : turn s - turn t = turn ((s+t)/2) * (turn b - turn (-b)) := by
    rw [mul_sub,← turn_add,← turn_add]
    rw [show (s+t)/2+b=s by unfold b; ring, show (s+t)/2 + -b=t by unfold b; ring]
  have hb : turn b - turn (-b) = (2:ℂ) * (Real.sin b:ℂ) * Complex.I := by
    rw [turn_formula,turn_formula,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
    ring
  rw [he,norm_mul,turn_unit,one_mul,hb,norm_mul,Complex.norm_I,mul_one,
    norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := b)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold b
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

theorem wave_lipschitz {k : ℝ} (hk : 0 ≤ k) {p : ℂ} (hp : ‖p‖ ≤ 1/4) (s t : ℝ) :
    ‖turn (k*ray p s) - turn (k*ray p t)‖ ≤ k/4*|s-t| := by
  refine (turn_lipschitz _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg hk,ray,ray,← Complex.sub_re,← mul_sub]
  calc
    _ ≤ k*(‖p‖ * ‖turn s - turn t‖) :=
      mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)) hk
    _ ≤ k*((1/4) * |s-t|) := mul_le_mul_of_nonneg_left
      (mul_le_mul hp (turn_lipschitz s t) (norm_nonneg _) (by norm_num)) hk
    _ = _ := by ring

theorem wave_mem {p : X → ℂ} (hp : Measurable p) (k t : ℝ) :
    MemLp (fun x => turn (k*ray (p x) t)) 2 μ := by
  apply MemLp.of_bound _ 1 (Filter.Eventually.of_forall (fun _ => (turn_unit _).le))
  have hm : Measurable (fun x => turn (k*ray (p x) t)) := by unfold ray turn; fun_prop
  exact hm.aestronglyMeasurable

def planeWave {p : X → ℂ} (hp : Measurable p) (k t : ℝ) : Field μ :=
  (wave_mem hp k t).toLp (fun x => turn (k*ray (p x) t))

theorem planeWave_value {p : X → ℂ} (hp : Measurable p) (k t : ℝ) :
    ∀ᵐ x ∂μ, planeWave (μ := μ) hp k t x = turn (k*ray (p x) t) :=
  (wave_mem hp k t).coeFn_toLp

theorem planeWave_continuous {p : X → ℂ} (hp : Measurable p)
    (hr : ∀ x, ‖p x‖ ≤ 1/4) {k : ℝ} (hk : 0 ≤ k) :
    Continuous (planeWave (μ := μ) hp k) := by
  let C := Real.sqrt (area μ) * (k/4)
  have hC : 0 ≤ C := by unfold C; positivity
  have bound (s t : ℝ) : dist (planeWave (μ := μ) hp k s) (planeWave hp k t) ≤ C * dist s t := by
    let u := planeWave (μ := μ) hp k
    have hb : ∀ᵐ x ∂μ, ‖(u s-u t) x‖^2 ≤ (k/4*|s-t|)^2 := by
      filter_upwards [Lp.coeFn_sub (u s) (u t),planeWave_value (μ := μ) hp k s,
        planeWave_value (μ := μ) hp k t] with x hx hs ht
      rw [hx]
      change ‖u s x-u t x‖^2 ≤ _
      unfold u
      rw [hs,ht]
      exact pow_le_pow_left₀ (norm_nonneg _) (wave_lipschitz hk (hr x) s t) 2
    rw [dist_eq_norm,Real.dist_eq]
    have hh := Real.sqrt_le_sqrt (norm_sq_bound hb)
    rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul area_nonneg,
      Real.sqrt_sq (by positivity)] at hh
    unfold C
    rw [mul_assoc]
    exact hh
  rw [Metric.continuous_iff]
  intro s ε he
  refine ⟨ε/(C+1),by positivity,?_⟩
  intro t ht
  have ht' := (lt_div_iff₀ (by positivity : 0 < C+1)).mp ht
  exact (bound t s).trans_lt (by nlinarith [show 0 ≤ dist t s from dist_nonneg])

theorem planeWave_integrable {p : X → ℂ} (hp : Measurable p)
    (hr : ∀ x, ‖p x‖ ≤ 1/4) {k : ℝ} (hk : 0 ≤ k) :
    Integrable (planeWave (μ := μ) hp k) arc := by
  have hc := planeWave_continuous (μ := μ) hp hr hk
  exact (hc.integrableOn_Icc (a := 0) (b := 2*Real.pi)).mono_set Ioc_subset_Icc_self

theorem mode_bound {a : ℝ} {A : ℝ → ℝ} (ha : 0 ≤ a) (hA : ∀ r, |A r| ≤ a)
    (N : ℕ) (p : ℂ) : |mode N A p| ≤ a := by
  have hu : ‖p/(‖p‖:ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hz : ‖p‖ = 0
    · simp [hz]
    · rw [div_self hz]
  have hv : |((p/(‖p‖:ℂ))^N).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu)
  rw [mode,abs_mul]
  exact (mul_le_mul (hA _) hv (abs_nonneg _) ha).trans_eq (mul_one _)

theorem physical_multiplier {p : X → ℂ} {A : ℝ → ℝ} {N : ℕ}
    {M : Bool → Operator (Field μ)}
    (hmul : ∀ s v, ∀ᵐ x ∂μ, M s v x = signedValue (fun z => mode N A (p z)) s x * v x)
    {a : ℝ} (ha : 0 ≤ a) (hA : ∀ r, |A r| ≤ a) (s : Bool) : ‖M s‖ ≤ a := by
  refine (M s).opNorm_le_bound ha ?_
  intro v
  have hv : ‖M s v‖ ≤ ‖(a:ℂ) • v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hmul s v,Lp.coeFn_smul (a:ℂ) v] with x hx hs
    rw [hx,hs]
    change ‖signedValue _ s x * v x‖ ≤ ‖(a:ℂ) * v x‖
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    cases s <;> simpa [signedValue,Complex.norm_real,Real.norm_eq_abs] using mode_bound ha hA N (p x)
  rwa [norm_smul,Complex.norm_real,Real.norm_of_nonneg ha] at hv

theorem solve_angles {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (G : Operator V) (M : Bool → Operator V)
    {a : ℝ} (hM : ∀ s, ‖M s‖ ≤ a) (hG : ‖G‖*a ≤ 1/2)
    (f : ℝ → V) (hf : Integrable f arc) :
    ∃ u : Bool → ℝ → V, (∀ s, Integrable (u s) arc) ∧
      ∀ s t, u s t = f t + G (M s (u s t)) := by
  obtain ⟨D,hD⟩ := inverse_family G M hM hG
  exact ⟨fun s t => D s (f t),fun s => (D s).integrable_comp hf,fun s t => hD s (f t)⟩

/-- Conditional only on the support geometry, explicitly represented
spatial maps and the free local bound. No assumed incident columns,
solution family, perturbed resolvent, or estimate of an angular matrix. -/
theorem construct_kernel {N : ℕ} (hN : 4 ≤ N) {k : ℝ}
    (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {p : X → ℂ} (hp : Measurable p) (hr : ∀ x, ‖p x‖ ≤ 1/4)
    {R : X → X} (hR : MeasurePreserving R μ μ)
    (hrot : ∀ x, p (R x) = p x * turn (-(Real.pi/N)))
    {m B C : ℝ} (hm : 2 ≤ m) (hB : 0 ≤ B) (hC : 0 ≤ C) (hlarge : 2*C*B ≤ N)
    (A : ℝ → ℝ) (hA : ∀ r, |A r| ≤ B/(N:ℝ)^m)
    {U : Operator (Field μ)} (hU : ∀ v, ∀ᵐ x ∂μ, U v x = v (R x))
    {G : Operator (Field μ)} {K : ℝ → ℂ}
    (hrep : ∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, K ‖p x-p y‖ * v y ∂μ)
    (hker : ∀ x, AEStronglyMeasurable (fun y => K ‖p x-p y‖) μ)
    (hG : ‖G‖ ≤ C*k)
    {M : Bool → Operator (Field μ)}
    (hmul : ∀ s v, ∀ᵐ x ∂μ, M s v x = signedValue (fun z => mode N A (p z)) s x * v x) :
    let f := planeWave (μ := μ) hp k
    ∃ u : Bool → ℝ → Field μ, (∀ s, Integrable (u s) arc) ∧
      (∀ s t, u s t = f t + G (M s (u s t))) ∧
      let D := measuredDifference (farConstant k) f M u
      SquareFinite D ∧ squareSum D ≤
        (4*((k^2 / Real.sqrt (8*Real.pi*k))/(2*Real.pi))*(B/(N:ℝ)^m) *
          (area μ * prefactor k^2 * decay N) * totalWeight)^2 := by
  let f := planeWave (μ := μ) hp k
  have hf : Integrable f arc := planeWave_integrable hp hr hk.le
  have hM := physical_multiplier hmul (by positivity : 0 ≤ B/(N:ℝ)^m) hA
  have hs := absorb_real_power (by omega : 1 ≤ N) hK hm hB hC hlarge hG
  obtain ⟨u,hu,he⟩ := solve_angles G M hM hs f hf
  have hcol := incident_column hp k hf
    (Filter.Eventually.of_forall (fun t => planeWave_value hp k t))
  exact ⟨u,hu,he,kernel_estimate hN hk.le hK hr hR hrot A hU (K := K)
    hrep hker hmul hM hs hf hu hcol
    (fun s => Filter.Eventually.of_forall (he s))⟩

#print axioms incident_arc
#print axioms incident_continuous
#print axioms column_value
#print axioms incident_mem
#print axioms test_integrability
#print axioms test_column
#print axioms incident_column
#print axioms turn_lipschitz
#print axioms wave_lipschitz
#print axioms wave_mem
#print axioms planeWave_value
#print axioms planeWave_continuous
#print axioms planeWave_integrable
#print axioms mode_bound
#print axioms physical_multiplier
#print axioms solve_angles
#print axioms construct_kernel

end Helmholtz.Optimality.AngularParity
end
