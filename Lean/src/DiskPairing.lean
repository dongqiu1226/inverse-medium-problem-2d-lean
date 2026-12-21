import DiskMeasurement
import CircularPairing

/-!
# Common kernel and density normalizations in Lemmas 5.1 and 5.8

The response of CircularPairing is complex bilinear. The physical
pairing in the disk is conjugate linear in its observed plane wave.
A conjugation of the *first* input converts the two conventions exactly.
The two factors of k are placed in the response, leaving the specified
farPrefactor outside.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Simple.CircularData

abbrev State := Field μ

theorem conjugate_mem (v : State) : MemLp (fun z => conj (v z)) 2 μ := by
  have h : Continuous (fun z : ℂ => conj z) := by fun_prop
  refine (Lp.memLp v).mono
    (h.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)) ?_
  filter_upwards with x
  rw [Complex.norm_conj]

def conjugateState (v : State) := (conjugate_mem v).toLp (fun z => conj (v z))

theorem conjugate_point (v : State) : ∀ᵐ x ∂μ, conjugateState v x = conj (v x) :=
  (conjugate_mem v).coeFn_toLp

theorem conjugate_involution (v : State) : conjugateState (conjugateState v) = v := by
  apply Lp.ext
  filter_upwards [conjugate_point (conjugateState v),conjugate_point v] with x h₁ h₂
  rw [h₁,h₂]
  simp

theorem conjugate_add (v w : State) :
    conjugateState (v+w) = conjugateState v + conjugateState w := by
  apply Lp.ext
  filter_upwards [conjugate_point (v+w),conjugate_point v,conjugate_point w,
    Lp.coeFn_add v w,Lp.coeFn_add (conjugateState v) (conjugateState w)]
    with x h₀ hv hw h ha
  simp only [h₀,h,ha,Pi.add_apply,hv,hw,map_add]

theorem conjugate_scale (c : ℂ) (v : State) :
    conjugateState (c • v) = conj c • conjugateState v := by
  apply Lp.ext
  filter_upwards [conjugate_point (c • v),conjugate_point v,
    Lp.coeFn_smul c v,Lp.coeFn_smul (conj c) (conjugateState v)] with x h₀ hv h hs
  simp only [h₀,h,hs,Pi.smul_apply,hv,smul_eq_mul,map_mul]

theorem conjugate_contract (v : State) : ‖conjugateState v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [conjugate_point v] with x hx
  rw [hx,Complex.norm_conj]

theorem conjugate_norm (v : State) : ‖conjugateState v‖ = ‖v‖ := by
  apply le_antisymm (conjugate_contract v)
  simpa only [conjugate_involution] using conjugate_contract (conjugateState v)

def bilinearCore (k : ℝ) (T : Operator State) : State →ₗ[ℂ] State →L[ℂ] ℂ where
  toFun g := (k:ℂ)^2 • ((innerSL ℂ (conjugateState g)).comp T)
  map_add' := by
    intro x y
    apply ContinuousLinearMap.ext
    intro w
    change (k:ℂ)^2 * inner ℂ (conjugateState (x+y)) (T w) =
      (k:ℂ)^2 * inner ℂ (conjugateState x) (T w) +
        (k:ℂ)^2 * inner ℂ (conjugateState y) (T w)
    rw [conjugate_add,inner_add_left,mul_add]
  map_smul' := by
    intro c x
    apply ContinuousLinearMap.ext
    intro w
    change (k:ℂ)^2 * inner ℂ (conjugateState (c • x)) (T w) =
      c * ((k:ℂ)^2 * inner ℂ (conjugateState x) (T w))
    rw [conjugate_scale,inner_smul_left]
    simp
    <;> ring

theorem core_norm (k : ℝ) (T : Operator State) (g : State) :
    ‖bilinearCore k T g‖ ≤ k^2 * ‖T‖ * ‖g‖ := by
  refine (bilinearCore k T g).opNorm_le_bound (by positivity) ?_
  intro x
  change ‖(k:ℂ)^2 * inner ℂ (conjugateState g) (T x)‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ k^2 * (‖conjugateState g‖ * (‖T‖*‖x‖)) :=
      mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))) (sq_nonneg _)
    _ = _ := by rw [conjugate_norm]; ring

def diskResponse (k : ℝ) (T : Operator State) : Response State :=
  (bilinearCore k T).mkContinuous (k^2 * ‖T‖) (core_norm k T)

theorem diskResponse_norm (k : ℝ) (T : Operator State) :
    ‖diskResponse k T‖ ≤ k^2 * ‖T‖ :=
  (diskResponse k T).opNorm_le_bound (by positivity) (core_norm k T)

def positiveWave (k : ℝ) : ℝ → State := planeWave point_measurable k
def negativeWave (k θ : ℝ) : State := conjugateState (positiveWave k θ)

theorem negative_point (k θ : ℝ) :
    ∀ᵐ x ∂μ, negativeWave k θ x = turn (-(k * projection θ x)) := by
  filter_upwards [conjugate_point (positiveWave k θ),planeWave_value (μ := μ)
    point_measurable k θ,phase_agrees θ] with x hx hp he
  unfold negativeWave
  rw [hx]
  unfold positiveWave projection
  rw [hp,he]
  simp only [turn_formula, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_mul]

theorem same_character (m : ℤ) (t : ℝ) : angular m t = character m t := rfl

theorem opposite_character (m : ℤ) (t : ℝ) :
    conj (angular m t) = character (-m) t := by
  rw [← same_character]
  unfold angular
  rw [Int.cast_neg,neg_mul]
  simp only [turn_formula, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_mul]

theorem same_entry (F : ℝ → ℝ → ℂ) (m n : ℤ) :
    coefficient F m n = fourierEntry F m n := by
  unfold coefficient normalized
  simp_rw [opposite_character,same_character]
  rw [div_eq_inv_mul] <;> rfl

theorem far_factor (k : ℝ) : farConstant k = farPrefactor k * (k:ℂ)^2 := by
  change turn (Real.pi/4) * (k:ℂ)^2 / (Real.sqrt (8*Real.pi*k):ℂ) =
    turn (Real.pi/4) / (Real.sqrt (8*Real.pi*k):ℂ) * (k:ℂ)^2
  ring

theorem response_identification {k a : ℝ} {N : ℕ} {M D : Bool → Operator State}
    {u : Bool → ℝ → State}
    (hM : ∀ s v, ∀ᵐ x ∂μ, M s v x = multiplier N a s x * v x)
    (hD : ∀ s α, D s (positiveWave k α) = u s α)
    (s : Bool) :
    physicalKernel k N a u s =
      measurement (diskResponse k ((M s).comp (D s))) (negativeWave k)
        (positiveWave k) (farPrefactor k) := by
  rw [← kernel_eq k N a u hM]
  funext β α
  change farConstant k * inner ℂ (positiveWave k β) (M s (u s α)) =
    farPrefactor k * ((k:ℂ)^2 *
      inner ℂ (conjugateState (negativeWave k β)) (M s (D s (positiveWave k α))))
  rw [negativeWave,conjugate_involution,hD,far_factor,mul_assoc]

/-- Produce the bilinear operator for a supplied physical far field.
No equality of Fourier coefficients or kernel responses is a premise.
This construction works simultaneously for the two actual signs. -/
theorem shared_operators {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    (h : Helmholtz.Radial.Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {F : Bool → ℝ → ℝ → ℂ} (hF : measured H k N (b/(N:ℝ)^m) F) :
    ∃ (G : Operator State) (M D : Bool → Operator State),
      (∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, green H k ‖x-y‖ * v y ∂μ) ∧
      (∀ s v, ∀ᵐ x ∂μ, M s v x = multiplier N (b/(N:ℝ)^m) s x * v x) ∧
      (∀ s v, D s v = v + G (M s (D s v))) ∧
      Unique G M ∧
      ∀ s, ‖diskResponse k ((M s).comp (D s))‖ ≤ 2*k^2*(|b|/(N:ℝ)^m) ∧
      F s = measurement (diskResponse k ((M s).comp (D s))) (negativeWave k)
        (positiveWave k) (farPrefactor k) := by
  obtain ⟨u,hu,hlim⟩ := hF
  have he := far_unique hlim (physical_limit d h hLimit hB hN hlarge hm hb hk hK hu)
  let a := b/(N:ℝ)^m
  obtain ⟨G,hrep,hg⟩ := free_operator d h hk
  choose M hM using multiplication_operator N a
  have hmul (s : Bool) (v : State) :
      ∀ᵐ x ∂μ, M s v x = signedValue (fun z => mode N (radialFactor a) (point z)) s x * v x := by
    filter_upwards [hM s v,domain_ae] with x hx hd
    rw [hx,multiplier_agrees N a s hd]
  have hm' := physical_multiplier hmul (abs_nonneg a) (factor_bound a)
  have hc := mul_nonneg freeC_nonneg (Real.sqrt_nonneg k)
  have hl : 2*(freeC*Real.sqrt k)*|b| ≤ N :=
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) hc)).trans
      (uniform_threshold hB hlarge hk hK)
  have ha : |a| = |b|/(N:ℝ)^m := by
    unfold a
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^m)]
  have hs : ‖G‖*|a| ≤ 1/2 := by
    rw [ha]
    exact absorb_real_power hN hK hm (abs_nonneg b) hc hl hg
  obtain ⟨D,hD⟩ := inverse_family G M hm' hs
  have h₁ (s : Bool) : ‖D s‖ ≤ 2 := by
    refine (D s).opNorm_le_bound (by norm_num) ?_
    intro v
    have hfield : Equation G (fun _ => v) M (fun t _ => D t v) := fun t _ => hD t v
    exact field_bound hfield hm' hs s 0
  have h₂ (s : Bool) (α : ℝ) : D s (positiveWave k α) = u s α := by
    have hd := hD s (positiveWave k α)
    have hf := recover_operator hrep hM hu s α
    apply sub_eq_zero.mp
    apply unique_small hm' hs s
    rw [map_sub,map_sub]
    exact (congrArg₂ (fun x y : State => x-y) hd hf).trans (by unfold positiveWave; abel)
  refine ⟨G,M,D,hrep,hM,hD,unique_small hm' hs,?_⟩
  intro s
  constructor
  · calc
      _ ≤ k^2 * ‖(M s).comp (D s)‖ := diskResponse_norm k _
      _ ≤ k^2 * (|a| * 2) :=
        mul_le_mul_of_nonneg_left (((M s).opNorm_comp_le _).trans
          (mul_le_mul (hm' s) (h₁ s) (norm_nonneg _) (abs_nonneg _))) (sq_nonneg _)
      _ = _ := by rw [ha]; ring
  · rw [he]
    exact response_identification hM h₂ s

theorem shared_response {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    (h : Helmholtz.Radial.Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {F : Bool → ℝ → ℝ → ℂ} (hF : measured H k N (b/(N:ℝ)^m) F) :
    ∃ Q : Bool → Response State, ∀ s : Bool,
      ‖Q s‖ ≤ 2*k^2*(|b|/(N:ℝ)^m) ∧
      F s = measurement (Q s) (negativeWave k) (positiveWave k) (farPrefactor k) := by
  obtain ⟨_,M,D,_,_,_,_,hQ⟩ := shared_operators d h hLimit hB hN hlarge hm hb hk hK hF
  exact ⟨fun s => diskResponse k ((M s).comp (D s)),hQ⟩

/-- The discrete coefficients already estimated in AngularKernel use
the same normalization and the same order of the two frequencies. -/
theorem measured_entries {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    (h : Helmholtz.Radial.Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 4 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {F : Bool → ℝ → ℝ → ℂ} (hF : measured H k N (b/(N:ℝ)^m) F) :
    let D := fun i j => fourierEntry (F false) i j - fourierEntry (F true) i j
    SquareFinite D ∧ squareSum D ≤
      (4*((k^2 / Real.sqrt (8*Real.pi*k))/(2*Real.pi))*(|b|/(N:ℝ)^m) *
        (area μ * prefactor k^2 * decay N) * totalWeight)^2 := by
  have hn : 1 ≤ N := by omega
  obtain ⟨v,hv,hlim⟩ := hF
  have he := far_unique hlim (physical_limit d h hLimit hB hn hlarge hm hb hk hK hv)
  let a := b/(N:ℝ)^m
  obtain ⟨G,hrep,hg⟩ := free_operator d h hk
  have hc := mul_nonneg freeC_nonneg (Real.sqrt_nonneg k)
  have hl : 2*(freeC*Real.sqrt k)*|b| ≤ N :=
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) hc)).trans
      (uniform_threshold hB hlarge hk hK)
  have ha : |a| = |b|/(N:ℝ)^m := by
    unfold a
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^m)]
  have hs : ‖G‖*|a| ≤ 1/2 := by
    rw [ha]
    exact absorb_real_power hn hK hm (abs_nonneg b) hc hl hg
  obtain ⟨U,hU⟩ := rotation_operator N
  choose M hM using multiplication_operator N a
  have hmul (s : Bool) (w : State) :
      ∀ᵐ x ∂μ, M s w x = signedValue (fun z => mode N (radialFactor a) (point z)) s x * w x := by
    filter_upwards [hM s w,domain_ae] with x hx hd
    rw [hx,multiplier_agrees N a s hd]
  have hrad (r : ℝ) : |radialFactor a r| ≤ |b|/(N:ℝ)^m := (factor_bound a r).trans_eq ha
  have hfree (w : State) :
      ∀ᵐ x ∂μ, G w x = ∫ y, green H k ‖point x - point y‖ * w y ∂μ := by
    filter_upwards [hrep w,domain_ae] with x hx hd
    rw [hx]
    apply integral_congr_ae
    filter_upwards [domain_ae] with y hy
    rw [distance_agrees hd hy]
  have hmeas (x : Helmholtz.Concentration.Plane) :
      AEStronglyMeasurable (fun y => green H k ‖point x-point y‖) μ :=
    ((green_measurable d k).comp (measurable_const.sub point_measurable).norm).aestronglyMeasurable
  obtain ⟨u,hu,hfield,hbound⟩ := construct_kernel hN hk hK point_measurable radius
    (spin_preserves N) (spin_point N) hm (abs_nonneg b) hc hl (radialFactor a) hrad
    hU (K := green H k) hfree hmeas hg hmul
  have huv := unique_angles hrep hs hv (original_equation hrep hM hfield)
  rw [huv] at he
  rw [he]
  unfold measuredDifference at hbound
  simp only [kernel_eq k N a u hM,same_entry] at hbound
  exact hbound

#print axioms conjugate_mem
#print axioms conjugate_point
#print axioms conjugate_involution
#print axioms conjugate_add
#print axioms conjugate_scale
#print axioms conjugate_contract
#print axioms conjugate_norm
#print axioms core_norm
#print axioms diskResponse_norm
#print axioms negative_point
#print axioms same_character
#print axioms opposite_character
#print axioms same_entry
#print axioms far_factor
#print axioms response_identification
#print axioms shared_operators
#print axioms shared_response
#print axioms measured_entries

end Helmholtz.Optimality.AngularParity.Disk
end
