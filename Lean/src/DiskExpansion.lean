import DiskPairing
import CircularParseval

/-!
# Absolute angular series for the two real plane waves

Class C, Lemmas 5.1 and 5.8. Construct the series in the very same
L² space on which the volume response acts. Both real directions of
the plane wave are obtained from the positive incident wave. The
angular index of a Taylor monomial with powers i and j is j−i.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Simple.CircularData

def winding (z : ℕ × ℕ) : ℤ := (z.2:ℤ)-(z.1:ℤ)

def monomialState {k : ℝ} (hk : 0 ≤ k) (t : ℝ) (z : ℕ × ℕ) : State :=
  (monomial_mem point_measurable radius hk t z.1 z.2).toLp _

theorem monomial_value {k : ℝ} (hk : 0 ≤ k) (t : ℝ) (z : ℕ × ℕ) :
    ∀ᵐ x ∂μ, monomialState hk t z x = monomial k t z.1 z.2 (point x) :=
  (monomial_mem point_measurable radius hk t z.1 z.2).coeFn_toLp

theorem monomial_angle (k t : ℝ) (i j : ℕ) (p : ℂ) :
    monomial k t i j p = angular (-(winding (i,j))) t * monomial k 0 i j p := by
  have hc : conj (turn t) = turn (-t) := by simp only [turn_formula, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_mul]
  have h₁ : positiveArg k p t = turn t * positiveArg k p 0 := by
    unfold positiveArg
    rw [turn_zero]
    ring
  have h₂ : negativeArg k p t = turn (-t) * negativeArg k p 0 := by
    unfold negativeArg
    rw [map_mul,hc,turn_zero,mul_one]
    ring
  have he : turn t^i * turn (-t)^j = angular (-(winding (i,j))) t := by
    unfold angular winding turn
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold monomial term
  rw [h₁,h₂,mul_pow,mul_pow,← he]
  ring

theorem monomial_smul {k : ℝ} (hk : 0 ≤ k) (t : ℝ) (z : ℕ × ℕ) :
    monomialState hk t z = angular (-(winding z)) t • monomialState hk 0 z := by
  apply Lp.ext
  filter_upwards [monomial_value hk t z,monomial_value hk 0 z,
    Lp.coeFn_smul (angular (-(winding z)) t) (monomialState hk 0 z)]
    with x hx hy hs
  rw [hx,monomial_angle,hs,Pi.smul_apply,hy,smul_eq_mul]

def major (k : ℝ) (i : ℕ) := (k/8)^i / (i.factorial:ℝ)

theorem major_pos {k : ℝ} (hk : 0 ≤ k) (i : ℕ) : 0 ≤ major k i := by
  unfold major
  positivity

set_option maxHeartbeats 1000000 in
theorem major_pair {k : ℝ} (hk : 0 ≤ k) :
    Summable (fun z : ℕ × ℕ => major k z.1 * major k z.2) := by
  have hs : HasSum (major k) (Real.exp (k/8)) := positive_series _
  have hh : ∀ z : ℕ × ℕ, 0 ≤ major k z.1 * major k z.2 :=
    fun z => mul_nonneg (major_pos hk _) (major_pos hk _)
  rw [summable_prod_of_nonneg hh]
  constructor
  · exact fun i => hs.summable.mul_left (major k i)
  · simpa only [tsum_mul_left,hs.tsum_eq] using hs.summable.mul_right (Real.exp (k/8))

theorem monomial_bound {k : ℝ} (hk : 0 ≤ k) (t : ℝ) (z : ℕ × ℕ) :
    ‖monomialState hk t z‖ ≤ Real.sqrt (area μ) * (major k z.1 * major k z.2) := by
  have hb : ∀ᵐ x ∂μ, ‖monomialState hk t z x‖^2 ≤ (major k z.1 * major k z.2)^2 := by
    filter_upwards [monomial_value hk t z] with x hx
    apply pow_le_pow_left₀ (norm_nonneg _)
    obtain ⟨h₁,h₂⟩ := argument_size hk (point x) t
    rw [hx,monomial,norm_mul,term_norm,term_norm,h₁,h₂]
    have ht : k/2*‖point x‖ ≤ k/8 :=
      (mul_le_mul_of_nonneg_left (radius x) (by positivity : 0 ≤ k/2)).trans_eq (by ring)
    unfold major
    gcongr
  have h := Real.sqrt_le_sqrt (norm_sq_bound hb)
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul area_nonneg,
    Real.sqrt_sq (mul_nonneg (major_pos hk _) (major_pos hk _))] at h
  exact h

theorem monomial_summable {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    Summable (fun z => ‖monomialState hk t z‖) :=
  Summable.of_nonneg_of_le (fun z => norm_nonneg _) (monomial_bound hk t)
    ((major_pair hk).mul_left (Real.sqrt (area μ)))

def box (L : ℕ) := Finset.range L ×ˢ Finset.range L

theorem box_exhaustive : Tendsto box atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro s
  filter_upwards [eventually_gt_atTop (s.sup (fun p : ℕ × ℕ => max p.1 p.2))] with L hL
  intro p hp
  have h : max p.1 p.2 < L := lt_of_le_of_lt
    (Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hp) hL
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (lt_of_le_of_lt (le_max_left _ _) h),
      Finset.mem_range.mpr (lt_of_le_of_lt (le_max_right _ _) h)⟩

theorem box_value {k : ℝ} (hk : 0 ≤ k) (t : ℝ) (L : ℕ) :
    ∀ᵐ x ∂μ, (∑ z ∈ box L, monomialState hk t z) x =
      taylor (positiveArg k (point x) t) L * taylor (negativeArg k (point x) t) L := by
  have hs := finite_representative (Finset.range L)
    (fun i => ∑ j ∈ Finset.range L, monomialState hk t (i,j))
    (fun i x => ∑ j ∈ Finset.range L, monomial k t i j (point x))
    (fun i => finite_representative (Finset.range L) _ _ (fun j => monomial_value hk t (i,j)))
  rw [box,Finset.sum_product]
  filter_upwards [hs] with x hx
  rw [hx]
  simp only [taylor,Finset.sum_mul,Finset.mul_sum,monomial]
  exact Finset.sum_comm

theorem box_tail {k : ℝ} (hk : 0 ≤ k) (t : ℝ) (L : ℕ) :
    ‖positiveWave k t - ∑ z ∈ box L, monomialState hk t z‖ ≤
      Real.sqrt (area μ) * (2*Real.exp (5*(k/8)) * ((1:ℝ)/4)^L) := by
  let D := 2*Real.exp (5*(k/8)) * ((1:ℝ)/4)^L
  have hd : 0 ≤ D := by unfold D; positivity
  let S := ∑ z ∈ box L, monomialState hk t z
  have hb : ∀ᵐ x ∂μ, ‖(positiveWave k t-S) x‖^2 ≤ D^2 := by
    filter_upwards [Lp.coeFn_sub (positiveWave k t) S,planeWave_value (μ := μ)
      point_measurable k t,box_value hk t L] with x hx hp hs
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [hx,Pi.sub_apply]
    unfold positiveWave S
    rw [hp,hs,wave_split]
    obtain ⟨h₁,h₂⟩ := argument_size hk (point x) t
    refine (double_remainder (h₁.trans h₂.symm) L).trans ?_
    have ht : k/2*‖point x‖ ≤ k/8 :=
      (mul_le_mul_of_nonneg_left (radius x) (by positivity : 0 ≤ k/2)).trans_eq (by ring)
    unfold D
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,h₁]
    gcongr
  have h := Real.sqrt_le_sqrt (norm_sq_bound hb)
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul area_nonneg,Real.sqrt_sq hd] at h
  exact h

theorem plane_double_sum {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    HasSum (monomialState hk t) (positiveWave k t) := by
  have hs := (monomial_summable hk t).of_norm.hasSum
  have hb : Tendsto (fun L => ∑ z ∈ box L, monomialState hk t z) atTop
      (𝓝 (∑' z, monomialState hk t z)) := by
    have ht : Tendsto (fun F : Finset (ℕ × ℕ) => ∑ z ∈ F, monomialState hk t z) atTop
        (𝓝 (∑' z, monomialState hk t z)) := hs
    exact ht.comp box_exhaustive
  have ht : Tendsto (fun L : ℕ => ((1:ℝ)/4)^L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hd : Tendsto (fun L : ℕ => Real.sqrt (area μ) *
      (2*Real.exp (5*(k/8))*((1:ℝ)/4)^L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (ht.const_mul (2*Real.exp (5*(k/8)))).const_mul (Real.sqrt (area μ))
  have he : Tendsto (fun L => ∑ z ∈ box L, monomialState hk t z) atTop
      (𝓝 (positiveWave k t)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hd.eventually (Iio_mem_nhds hε)] with L hL
    rw [dist_comm,dist_eq_norm]
    exact (box_tail hk t L).trans_lt hL
  have hEq := tendsto_nhds_unique hb he
  rw [← hEq]
  exact hs

abbrev Fiber (n : ℤ) := {z : ℕ × ℕ // winding z = n}

def grouped {k : ℝ} (hk : 0 ≤ k) (n : ℤ) : State :=
  ∑' z : Fiber n, monomialState hk 0 z.val

theorem fiber_norm {k : ℝ} (hk : 0 ≤ k) (n : ℤ) :
    Summable (fun z : Fiber n => ‖monomialState hk 0 z.val‖) :=
  (monomial_summable hk 0).comp_injective Subtype.val_injective

theorem grouped_norm {k : ℝ} (hk : 0 ≤ k) : Summable (fun n => ‖grouped hk n‖) := by
  let f (z : ℕ × ℕ) := ‖monomialState hk 0 z‖
  let g (n : ℤ) := ∑' z : Fiber n, f z.val
  have hs : HasSum (fun z : Σ n : ℤ, Fiber n => f z.2.val) (∑' z, f z) :=
    (Equiv.sigmaFiberEquiv winding).hasSum_iff.mpr (monomial_summable hk 0).hasSum
  have hg : HasSum g (∑' z, f z) := hs.sigma (fun n => (fiber_norm hk n).hasSum)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_tsum_le_tsum_norm (fiber_norm hk n)) hg.summable

theorem grouped_sum {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    HasSum (fun n => sectionMode (grouped hk) n t) (positiveWave k t) := by
  have hs : HasSum (fun z : Σ n : ℤ, Fiber n => monomialState hk t z.2.val)
      (positiveWave k t) :=
    (Equiv.sigmaFiberEquiv winding).hasSum_iff.mpr (plane_double_sum hk t)
  refine hs.sigma ?_
  intro n
  have he : (fun z : Fiber n => monomialState hk t z.val) =
      fun z : Fiber n => character (-n) t • monomialState hk 0 z.val := by
    funext z
    rw [monomial_smul,z.property,same_character]
  change HasSum (fun z : Fiber n => monomialState hk t z.val) (sectionMode (grouped hk) n t)
  rw [he]
  exact (fiber_norm hk n).of_norm.hasSum.const_smul (character (-n) t)

/-- Removing the phase i^n gives a common family for the incident and
outgoing plane waves. Identification with a chosen Bessel convention
is a separate statement, not needed for Parseval. -/
def radialColumns {k : ℝ} (hk : 0 ≤ k) (n : ℤ) : State :=
  ((Complex.I)^n)⁻¹ • grouped hk n

theorem phase_restore {k : ℝ} (hk : 0 ≤ k) :
    planeMode Complex.I (radialColumns hk) = grouped hk := by
  funext n
  rw [planeMode,radialColumns,smul_smul,mul_inv_cancel₀ (zpow_ne_zero n Complex.I_ne_zero),one_smul]

theorem expansion_positive {k : ℝ} (hk : 0 ≤ k) :
    Expansion (positiveWave k) (planeMode Complex.I (radialColumns hk)) := by
  rw [phase_restore]
  exact ⟨planeWave_continuous point_measurable radius hk,grouped_norm hk,grouped_sum hk⟩

theorem opposite_direction (k t : ℝ) : negativeWave k t = positiveWave k (t-Real.pi) := by
  apply Lp.ext
  filter_upwards [negative_point k t,planeWave_value (μ := μ) point_measurable k (t-Real.pi),
    phase_agrees (t-Real.pi)] with x hx hp he
  unfold positiveWave
  rw [hx,hp,he,projection,Real.cos_sub,Real.sin_sub,Real.cos_pi,Real.sin_pi]
  congr 1
  ring

theorem character_half (n : ℤ) (t : ℝ) :
    character (-n) (t-Real.pi) = character (-n) t * (-1:ℂ)^n := by
  have hc : turn ((n:ℝ)*Real.pi) = (-1:ℂ)^n := by
    rw [turn,Complex.ofReal_mul,Complex.ofReal_intCast,mul_assoc,Complex.exp_int_mul,
      Complex.exp_pi_mul_I]
  rw [← same_character,← same_character,angular,angular,← hc,← turn_add]
  congr 1
  push_cast
  ring

theorem opposite_restore {k : ℝ} (hk : 0 ≤ k) (n : ℤ) :
    planeMode (-Complex.I) (radialColumns hk) n = (-1:ℂ)^n • grouped hk n := by
  change (-Complex.I)^n • radialColumns hk n = _
  rw [show -Complex.I = (-1:ℂ)*Complex.I by ring,mul_zpow,mul_smul]
  exact congrArg (fun v : State => (-1:ℂ)^n • v) (congrFun (phase_restore hk) n)

theorem expansion_negative {k : ℝ} (hk : 0 ≤ k) :
    Expansion (negativeWave k) (planeMode (-Complex.I) (radialColumns hk)) := by
  constructor
  · rw [show negativeWave k = fun t => positiveWave k (t-Real.pi) from
      funext (opposite_direction k)]
    exact (expansion_positive hk).1.comp (continuous_id.sub continuous_const)
  constructor
  · have he : (fun n => ‖planeMode (-Complex.I) (radialColumns hk) n‖) =
        fun n => ‖grouped hk n‖ := by
      funext n
      rw [opposite_restore,norm_smul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul]
    rw [he]
    exact grouped_norm hk
  · intro t
    have he : (fun n => sectionMode (planeMode (-Complex.I) (radialColumns hk)) n t) =
        fun n => sectionMode (grouped hk) n (t-Real.pi) := by
      funext n
      rw [sectionMode,sectionMode,opposite_restore,character_half,mul_smul]
    rw [he,opposite_direction]
    exact grouped_sum hk _

theorem measured_parseval {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    (h : Helmholtz.Radial.Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {F : Bool → ℝ → ℝ → ℂ} (hF : measured H k N (b/(N:ℝ)^m) F) :
    Tendsto (fun J : Finset ℤ => block J (fun β α => F false β α - F true β α))
      atTop (𝓝 (arcError F ^ 2)) := by
  obtain ⟨Q,hQ⟩ := shared_response d h hLimit hB hN hlarge hm hb hk hK hF
  let A := Q false - Q true
  let w := fun β α => F false β α - F true β α
  have he : w = measurement A (negativeWave k) (positiveWave k) (farPrefactor k) := by
    funext β α
    unfold w A
    rw [(hQ false).2,(hQ true).2]
    simp only [measurement,ContinuousLinearMap.sub_apply,mul_sub]
  have hp := parseval A (expansion_negative hk.le) (expansion_positive hk.le) (farPrefactor k)
  rw [← he] at hp
  have hpow : arcError F ^ 2 = areaEnergy w := by
    unfold arcError continuousError
    exact Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
  rw [hpow]
  exact hp

#print axioms monomial_value
#print axioms monomial_angle
#print axioms monomial_smul
#print axioms major_pos
#print axioms major_pair
#print axioms monomial_bound
#print axioms monomial_summable
#print axioms box_exhaustive
#print axioms box_value
#print axioms box_tail
#print axioms plane_double_sum
#print axioms fiber_norm
#print axioms grouped_norm
#print axioms grouped_sum
#print axioms phase_restore
#print axioms expansion_positive
#print axioms opposite_direction
#print axioms character_half
#print axioms opposite_restore
#print axioms expansion_negative
#print axioms measured_parseval

end Helmholtz.Optimality.AngularParity.Disk
end
