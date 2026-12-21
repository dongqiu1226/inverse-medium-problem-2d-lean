import AngularTruncation

/-!
# Uniform attenuation, in the continuous angular variables

Class C, Lemma 5.8. The polynomial approximation has no matrix entry
in the difference of the two full scattering responses. Hence the
continuous kernel itself is small. This route does not require a
Parseval identity for two angular variables.
-/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Helmholtz.Optimality.AngularParity

def monomial (k t : ℝ) (i j : ℕ) (p : ℂ) :=
  term (positiveArg k p t) i * term (negativeArg k p t) j

theorem monomial_rotation {N : ℕ} (k t : ℝ) (i j : ℕ) (p : ℂ) :
    monomial k t i j (p * turn (-(Real.pi/N))) =
      rootPhase N ((j:ℤ)-(i:ℤ)) * monomial k t i j p := by
  let b := Real.pi / (N:ℝ)
  have hc : conj (turn (-b)) = turn b := by
    rw [turn_formula, turn_formula, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, neg_mul_neg]
  have h₁ : positiveArg k (p * turn (-b)) t = turn (-b) * positiveArg k p t := by
    unfold positiveArg
    ring
  have h₂ : negativeArg k (p * turn (-b)) t = turn b * negativeArg k p t := by
    unfold negativeArg
    rw [map_mul,map_mul,hc,map_mul]
    ring
  have he : turn (-b)^i * turn b^j = rootPhase N ((j:ℤ)-(i:ℤ)) := by
    rw [← turn_root]
    unfold turn
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    unfold b
    push_cast
    ring
  unfold monomial term
  rw [h₁,h₂,mul_pow,mul_pow,← he]
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem finite_representative (S : Finset ℕ) (F : ℕ → Field μ) (g : ℕ → X → ℂ)
    (h : ∀ i, ∀ᵐ x ∂μ, F i x = g i x) :
    ∀ᵐ x ∂μ, (∑ i ∈ S, F i) x = ∑ i ∈ S, g i x := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 μ
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ S, F i),h a,ih] with x hx he ht
    rw [hx,Pi.add_apply,he,ht,Finset.sum_insert ha]

theorem monomial_mem {p : X → ℂ} (hp : Measurable p) (hr : ∀ x, ‖p x‖ ≤ 1/4)
    {k : ℝ} (hk : 0 ≤ k) (t : ℝ) (i j : ℕ) :
    MemLp (fun x => monomial k t i j (p x)) 2 μ := by
  have hm : Measurable (fun x => monomial k t i j (p x)) := by
    unfold monomial term positiveArg negativeArg
    fun_prop
  refine MemLp.of_bound hm.aestronglyMeasurable
    (((k/2*(1/4))^i / (i.factorial:ℝ)) * ((k/2*(1/4))^j / (j.factorial:ℝ))) ?_
  filter_upwards with x
  obtain ⟨ha,hb⟩ := argument_size hk (p x) t
  rw [monomial,norm_mul,term_norm,term_norm,ha,hb]
  have h := hr x
  gcongr

theorem approximate_wave {N : ℕ} {k : ℝ} (hk : 0 ≤ k) (hK : k ≤ 2*N/Real.exp 1)
    {p : X → ℂ} (hp : Measurable p) (hr : ∀ x, ‖p x‖ ≤ 1/4)
    {R : X → X} (hR : MeasurePreserving R μ μ)
    (hrot : ∀ x, p (R x) = p x * turn (-(Real.pi/N)))
    {U : Operator (Field μ)} (hU : ∀ v, ∀ᵐ x ∂μ, U v x = v (R x))
    (t : ℝ) :
    let y := planeWave (μ := μ) hp k t
    ‖y‖ ≤ Real.sqrt (area μ) ∧
    ∃ v : Field μ, Low U N v ∧ ‖y-v‖ ≤ finiteTail N * Real.sqrt (area μ) := by
  let F (i j : ℕ) : Field μ := (monomial_mem hp hr hk t i j).toLp _
  have hf (i j : ℕ) : ∀ᵐ x ∂μ, F i j x = monomial k t i j (p x) :=
    (monomial_mem hp hr hk t i j).coeFn_toLp
  let S := Finset.range (truncation N)
  let v := ∑ i ∈ S, ∑ j ∈ S, F i j
  have hv : Low U N v := by
    refine low_sum S _ ?_
    intro i hi
    refine low_sum S _ ?_
    intro j hj
    have hl : 2*((j:ℤ)-(i:ℤ)).natAbs < N := by
      have h₁ := Finset.mem_range.mp hi
      have h₂ := Finset.mem_range.mp hj
      unfold truncation at h₁ h₂
      omega
    refine Low.eigen _ _ hl ?_
    apply Lp.ext
    filter_upwards [hU (F i j),hR.quasiMeasurePreserving.ae (hf i j),
      hf i j,Lp.coeFn_smul (rootPhase N ((j:ℤ)-(i:ℤ))) (F i j)] with x hx hRx ht hs
    change F i j (R x) = monomial k t i j (p (R x)) at hRx
    rw [hx,hRx,hrot,monomial_rotation,hs]
    change _ = rootPhase N ((j:ℤ)-(i:ℤ)) * F i j x
    rw [ht]
  have hpoint : ∀ᵐ x ∂μ, v x =
      taylor (positiveArg k (p x) t) (truncation N) *
      taylor (negativeArg k (p x) t) (truncation N) := by
    have hsum := finite_representative S (fun i => ∑ j ∈ S, F i j)
      (fun i x => ∑ j ∈ S, monomial k t i j (p x))
      (fun i => finite_representative S (F i) _ (hf i))
    filter_upwards [hsum] with x hx
    unfold v
    rw [hx]
    simp only [taylor,S,Finset.sum_mul,Finset.mul_sum,monomial]
    exact Finset.sum_comm
  let y := planeWave (μ := μ) hp k t
  have hy := planeWave_value (μ := μ) hp k t
  have hnorm : ‖y‖^2 ≤ area μ * 1 := by
    apply norm_sq_bound
    filter_upwards [hy] with x hx
    unfold y
    rw [hx,turn_unit,one_pow]
  have hδ : 0 ≤ finiteTail N := by unfold finiteTail; positivity
  have hdiff : ‖y-v‖^2 ≤ area μ * (finiteTail N)^2 := by
    apply norm_sq_bound
    filter_upwards [Lp.coeFn_sub y v,hy,hpoint] with x hx ha hb
    rw [hx,Pi.sub_apply,hb]
    unfold y
    rw [ha]
    exact pow_le_pow_left₀ (norm_nonneg _) (uniform_truncation hk hK (hr x) t) 2
  have h₁ := Real.sqrt_le_sqrt hnorm
  have h₂ := Real.sqrt_le_sqrt hdiff
  rw [Real.sqrt_sq (norm_nonneg _),mul_one] at h₁
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul area_nonneg,Real.sqrt_sq hδ,mul_comm] at h₂
  exact ⟨h₁,v,hv,h₂⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def response (M D : Bool → Operator V) :=
  (M false).comp (D false) - (M true).comp (D true)

theorem response_bound {G : Operator V} {M D : Bool → Operator V}
    {a : ℝ} (hM : ∀ s, ‖M s‖ ≤ a) (hG : ‖G‖*a ≤ 1/2)
    (hD : ∀ s x, D s x = x + G (M s (D s x))) (x : V) :
    ‖response M D x‖ ≤ 4*a*‖x‖ := by
  have ha := (norm_nonneg _).trans (hM false)
  have he : Equation G (fun _ => x) M (fun s _ => D s x) := fun s _ => hD s x
  have hb (s : Bool) : ‖M s (D s x)‖ ≤ a * (2*‖x‖) :=
    ((M s).le_opNorm _).trans
      (mul_le_mul (hM s) (field_bound he hM hG s 0) (norm_nonneg _) ha)
  exact (norm_sub_le _ _).trans ((add_le_add (hb false) (hb true)).trans_eq (by ring))

theorem response_rotation {U G : Operator V} {M D : Bool → Operator V}
    (huniq : Unique G M) (hG : ∀ x, U (G x) = G (U x))
    (hM : ∀ s x, U (M s x) = M (!s) (U x))
    (hD : ∀ s x, D s x = x + G (M s (D s x))) (x : V) :
    U (response M D x) = -response M D (U x) := by
  have h (s : Bool) : U (D s x) = D (!s) (U x) := by
    have h₁ := congrArg U (hD s x)
    rw [map_add,hG,hM] at h₁
    have h₂ := hD (!s) (U x)
    apply sub_eq_zero.mp
    apply huniq (!s)
    rw [map_sub,map_sub]
    exact (congrArg₂ (fun a b : V => a-b) h₁ h₂).trans (by abel)
  change U (M false (D false x) - M true (D true x)) =
    -(M false (D false (U x)) - M true (D true (U x)))
  rw [map_sub,hM,hM,h,h]
  change M true (D true (U x)) - M false (D false (U x)) = _
  abel

def uniformError (μ : Measure X) (k a : ℝ) (N : ℕ) :=
  ‖farConstant k‖ * (4*a * area μ * finiteTail N * (2+finiteTail N))

/-- Actual continuous kernel bound for every pair of real angles, prior
to any angular integration. The diameter constraint is encoded through
the radius 1/4. The integer threshold is independent of both angles. -/
theorem continuous_kernel {N : ℕ} (hN : 1 ≤ N) {k : ℝ}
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
    ∃ u : Bool → ℝ → Field μ, (∀ s, Continuous (u s)) ∧
      (∀ s t, u s t = f t + G (M s (u s t))) ∧
      ∀ β α : ℝ, ‖angularKernel (farConstant k) f M u false β α -
        angularKernel (farConstant k) f M u true β α‖ ≤ uniformError μ k (B/(N:ℝ)^m) N := by
  let f := planeWave (μ := μ) hp k
  let a := B/(N:ℝ)^m
  have ha : 0 ≤ a := by unfold a; positivity
  have hM := physical_multiplier hmul ha hA
  have hs := absorb_real_power hN hK hm hB hC hlarge hG
  obtain ⟨D,hD⟩ := inverse_family G M hM hs
  let u (s : Bool) (t : ℝ) := D s (f t)
  have hq : ∀ᵐ x ∂μ, mode N A (p (R x)) = -mode N A (p x) :=
    Filter.Eventually.of_forall fun x => by rw [hrot,mode_rotation hN]
  have hg := rotate_green (g := fun x y => K ‖p x-p y‖) hR hU hrep hker
    (radial_green hrot K)
  have hr' := rotate_contrast (q := fun x => mode N A (p x)) hq hR hU hmul
  have ht := response_rotation (unique_small hM hs) hg hr' hD
  refine ⟨u,fun s => (D s).continuous.comp (planeWave_continuous hp hr hk.le),
    fun s t => hD s (f t),?_⟩
  intro β α
  obtain ⟨hβ,v,hv,he⟩ := approximate_wave hk.le hK hp hr hR hrot hU β
  obtain ⟨hα,w,hw,he'⟩ := approximate_wave hk.le hK hp hr hR hrot hU α
  have hδ : 0 ≤ finiteTail N := by unfold finiteTail; positivity
  have hb := signal_estimate hN (rotate_unitary hR hU) ht
    (by positivity : 0 ≤ 4*a) (Real.sqrt_nonneg _) hδ
    (response_bound hM hs hD) hβ hα hv hw he he'
  rw [Real.sq_sqrt area_nonneg] at hb
  rw [angularKernel,angularKernel,← mul_sub,← inner_sub_right,norm_mul]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

/-- Actual L² arc-length product, not the discrete coefficient sum. -/
def continuousError (F : ℝ → ℝ → ℂ) :=
  Real.sqrt (∫ z : ℝ × ℝ, ‖F z.1 z.2‖^2 ∂arc.prod arc)

theorem arc_area : area (arc.prod arc) = (2*Real.pi)^2 := by
  have h : arc univ = ENNReal.ofReal (2*Real.pi) := by
    rw [arc,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,sub_zero]
  have hp : (univ : Set (ℝ × ℝ)) = (univ : Set ℝ) ×ˢ (univ : Set ℝ) := by ext; simp
  rw [area,hp,Measure.prod_prod,h,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*Real.pi),pow_two]

theorem continuous_bound {F : ℝ → ℝ → ℂ}
    (hc : Continuous (fun z : ℝ × ℝ => F z.1 z.2))
    {A : ℝ} (ha : 0 ≤ A) (h : ∀ β α, ‖F β α‖ ≤ A) :
    Integrable (fun z : ℝ × ℝ => ‖F z.1 z.2‖^2) (arc.prod arc) ∧
      continuousError F ≤ 2*Real.pi*A := by
  let μ := arc.prod arc
  have he : ∀ᵐ z : ℝ × ℝ ∂μ, ‖F z.1 z.2‖^2 ≤ A^2 :=
    Filter.Eventually.of_forall (fun z => pow_le_pow_left₀ (norm_nonneg _) (h _ _) 2)
  have hi : Integrable (fun z : ℝ × ℝ => ‖F z.1 z.2‖^2) μ := by
    refine (integrable_const (A^2)).mono' (hc.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [he] with z hz
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨hi,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  refine (integral_mono_ae hi (integrable_const _) he).trans_eq ?_
  rw [integral_const,smul_eq_mul,mul_pow]
  change area (arc.prod arc) * A^2 = _
  rw [arc_area]

theorem far_modulus {k : ℝ} (hk : 0 < k) :
    ‖farConstant k‖ = k*Real.sqrt k / Real.sqrt (8*Real.pi) := by
  rw [farConstant,norm_div,norm_mul,turn_unit,one_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hk.le,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul (by positivity : 0 ≤ 8*Real.pi)]
  have h := Real.sqrt_pos.mpr hk
  have hp := Real.sqrt_pos.mpr (by positivity : 0 < 8*Real.pi)
  field_simp
  <;> nlinarith [Real.sq_sqrt hk.le,congrArg (fun t => k*t) (Real.sq_sqrt hk.le)]

theorem uniform_to_L2 {k a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) {N : ℕ}
    {F : ℝ → ℝ → ℂ} (hc : Continuous (fun z : ℝ × ℝ => F z.1 z.2))
    (h : ∀ β α, ‖F β α‖ ≤ uniformError μ k a N) :
    Integrable (fun z : ℝ × ℝ => ‖F z.1 z.2‖^2) (arc.prod arc) ∧
    continuousError F ≤
      64*Real.pi*(k*Real.sqrt k / Real.sqrt (8*Real.pi))*a*area μ*
        (Real.exp 1/4)^(truncation N) := by
  have hd : 0 ≤ finiteTail N := by unfold finiteTail; positivity
  have hd' : finiteTail N ≤ 2 := by
    have ht : (Real.exp 1/4)^(truncation N) ≤ 1 := pow_le_one₀ finite_ratio.1.le finite_ratio.2.le
    unfold finiteTail
    linarith
  have hμ : 0 ≤ area μ := area_nonneg
  have hn : 0 ≤ uniformError μ k a N := by unfold uniformError; positivity
  obtain ⟨hi,hb⟩ := continuous_bound hc hn h
  refine ⟨hi,hb.trans ?_⟩
  rw [uniformError,far_modulus hk]
  calc
    _ ≤ 2*Real.pi*((k*Real.sqrt k / Real.sqrt (8*Real.pi)) *
        (4*a*area μ*finiteTail N*4)) := by gcongr; linarith
    _ = _ := by unfold finiteTail; ring

theorem disk_measurement {N : ℕ} (hN : 1 ≤ N) {k : ℝ}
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
    ∃ u : Bool → ℝ → Field μ, (∀ s, Continuous (u s)) ∧
      (∀ s t, u s t = f t + G (M s (u s t))) ∧
      let F := fun β α => angularKernel (farConstant k) f M u false β α -
        angularKernel (farConstant k) f M u true β α
      Integrable (fun z : ℝ × ℝ => ‖F z.1 z.2‖^2) (arc.prod arc) ∧
      continuousError F ≤
        64*Real.pi*(k*Real.sqrt k / Real.sqrt (8*Real.pi))*(B/(N:ℝ)^m)*area μ*
          (Real.exp 1/4)^(truncation N) := by
  obtain ⟨u,hu,he,hb⟩ := continuous_kernel hN hk hK hp hr hR hrot hm hB hC hlarge A hA
    hU (K := K) hrep hker hG hmul
  refine ⟨u,hu,he,?_⟩
  let f := planeWave (μ := μ) hp k
  let F := fun β α => angularKernel (farConstant k) f M u false β α -
    angularKernel (farConstant k) f M u true β α
  have hf : Continuous f := planeWave_continuous hp hr hk.le
  have hc : Continuous (fun z : ℝ × ℝ => F z.1 z.2) := by
    have h₀ := hu false
    have h₁ := hu true
    unfold F angularKernel
    fun_prop
  exact uniform_to_L2 hk (by positivity : 0 ≤ B/(N:ℝ)^m) hc hb

#print axioms monomial_rotation
#print axioms finite_representative
#print axioms monomial_mem
#print axioms approximate_wave
#print axioms response_bound
#print axioms response_rotation
#print axioms continuous_kernel
#print axioms arc_area
#print axioms continuous_bound
#print axioms far_modulus
#print axioms uniform_to_L2
#print axioms disk_measurement

end Helmholtz.Optimality.AngularParity
end
