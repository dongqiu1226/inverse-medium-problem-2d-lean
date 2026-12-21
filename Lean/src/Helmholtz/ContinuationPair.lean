import Helmholtz.ShiftedSynthesis

/-!
Proposition 3.3. A concrete bilinear form on two copies of a Fourier
model for extended local H² fields. Frequencies have angular units.
The normalization and the reflection of the input coefficients are
absorbed into u, so the synthesis has the same sign as angularFourier.
No continuation estimate or product theorem is assumed in this file.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology ComplexConjugate
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Acoustic
open Helmholtz.ScatteringPhysical Helmholtz.Continuation.GrafDensity

namespace Helmholtz.Continuation.Original.Sobolev

local instance twoPiAngle : Fact (0 < 2 * π) := ⟨by positivity⟩
local notation "W" => Helmholtz.Nontrapping.weight

abbrev Coeff := Lp ℂ 2 (volume : Measure ℂ)
def halfW (x : ℂ) := Real.sqrt (W x)
def cap (x : ℂ) := halfW x / (W x)^2
def capCost := Real.sqrt (∫ x : ℂ, cap x ^ 2)
def dualCost := turn * 2 * capCost
def amplitude (u : Coeff) (ξ : ℂ) := (((W ξ)^2 : ℝ) : ℂ)⁻¹ * u ξ
def wave (ξ x : ℂ) := Complex.exp (-Complex.I * ((conj ξ * x).re : ℂ))
def realise (u : Coeff) (x : ℂ) := ∫ ξ : ℂ, wave ξ x * amplitude u ξ

theorem wpos (x : ℂ) : 0 < W x := lt_of_lt_of_le zero_lt_one (weight_bounds x).1

theorem half_one (x : ℂ) : 1 ≤ halfW x :=
  Real.le_sqrt_of_sq_le (by simpa using (weight_bounds x).1)

theorem half_pos (x : ℂ) : 0 < halfW x := lt_of_lt_of_le zero_lt_one (half_one x)

theorem half_add (x y : ℂ) : halfW (x+y) ≤ 2 * halfW x * halfW y := by
  have hx := weight_bounds x
  have hy := weight_bounds y
  have h₁ := le_mul_of_one_le_right (wpos x).le hy.1
  have h₂ := le_mul_of_one_le_left (wpos y).le hx.1
  unfold halfW
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (wpos x).le, Real.sq_sqrt (wpos y).le]
  linarith [(weight_bounds (x+y)).2.2, norm_add_le x y, hx.2.1, hy.2.1, hx.1]

/-- C. Proposition 3.3, lines 673–702. The margin 3 > 2 is used once.
The function squared here is exactly the Japanese bracket to power -3. -/
theorem cap_mem : MemLp cap 2 volume := by
  have hw : Continuous W := by unfold Helmholtz.Nontrapping.weight; fun_prop
  have hc : Continuous cap := hw.sqrt.div (hw.pow 2) (fun x => pow_ne_zero _ (wpos x).ne')
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ))
    (by norm_num [Complex.finrank_real_complex] : (Module.finrank ℝ ℂ : ℝ) < 3)
  apply hi.congr
  filter_upwards with x
  change (1 + ‖x‖ ^ 2) ^ (-(3:ℝ)/2) = cap x ^ 2
  rw [show -(3:ℝ)/2 = (1/2:ℝ)*(-(3:ℝ)) by norm_num, Real.rpow_mul (by positivity),
    ← Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
  rw [show (3 : ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, cap, div_pow, halfW,
    Real.sq_sqrt (wpos x).le]
  change ((W x)^3)⁻¹ = W x / ((W x)^2)^2
  have hx := wpos x
  field_simp <;> ring

theorem cap_one (x : ℂ) : cap x ≤ 1 := by
  have hx := (weight_bounds x).1
  rw [cap, div_le_iff₀ (pow_pos (wpos x) 2), one_mul]
  have h : W x ≤ (W x)^2 := by nlinarith
  exact (Real.sqrt_le_iff.mpr ⟨(wpos x).le, h⟩).trans h

theorem amplitude_eq (u : Coeff) (x : ℂ) :
    halfW x * ‖amplitude u x‖ = cap x * ‖u x‖ := by
  rw [amplitude, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), cap, div_eq_mul_inv, mul_assoc]

theorem dualCost_nonneg : 0 ≤ dualCost := by
  unfold dualCost capCost turn
  positivity

/-- Cauchy–Schwarz with a real weight and a complex L² vector. -/
theorem cauchy {f : ℂ → ℝ} (hf : MemLp f 2 volume) (u : Coeff) :
    Integrable (fun x => f x * ‖u x‖) ∧
    (∫ x, f x * ‖u x‖) ≤ Real.sqrt (∫ x, f x ^ 2) * ‖u‖ := by
  have hu := (Lp.memLp u).norm
  refine ⟨hf.integrable_mul hu, ?_⟩
  let F := hf.toLp f
  let U := hu.toLp (fun x => ‖u x‖)
  have hF : ‖F‖ ^ 2 = ∫ x, f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    simp only [F, Real.inner_apply, hx, sq]
  have hU : ‖U‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    simp only [U, Real.inner_apply, hx, real_inner_self_eq_norm_sq, norm_norm, sq]
  have hU' : ‖U‖ = ‖u‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hU
  have hFU : (∫ x, f x * ‖u x‖) = inner ℝ F U := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hu.coeFn_toLp] with x hx hux
    simp only [F, U, Real.inner_apply, hx, hux]
  rw [hFU, ← hF, Real.sqrt_sq (norm_nonneg _), ← hU']
  exact real_inner_le_norm F U

theorem weighted_mass (u : Coeff) :
    Integrable (fun x => halfW x * ‖amplitude u x‖) ∧
    (∫ x, halfW x * ‖amplitude u x‖) ≤ capCost * ‖u‖ := by
  simp_rw [amplitude_eq]
  exact cauchy cap_mem u

theorem amplitude_integrable (u : Coeff) : Integrable (amplitude u) := by
  have hw : Continuous W := by unfold Helmholtz.Nontrapping.weight; fun_prop
  have hc : Continuous (fun x => (((W x)^2 : ℝ) : ℂ)⁻¹) := by
    apply Continuous.inv₀
    · fun_prop
    · intro x
      exact_mod_cast (pow_ne_zero 2 (wpos x).ne')
  exact (weighted_mass u).1.mono' (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun x => le_mul_of_one_le_left (norm_nonneg _) (half_one x))

theorem wave_norm (ξ x : ℂ) : ‖wave ξ x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

theorem wave_add (ξ η x : ℂ) : wave (ξ + η) x = wave ξ x * wave η x := by
  simp only [wave, map_add, add_mul, Complex.add_re, Complex.ofReal_add, mul_add,
    Complex.exp_add]

theorem synthesis_integrable (u : Coeff) (x : ℂ) :
    Integrable (fun ξ => wave ξ x * amplitude u ξ) := by
  have hw : Continuous (fun ξ => wave ξ x) := by unfold wave; fun_prop
  refine (amplitude_integrable u).norm.mono'
    (hw.aestronglyMeasurable.mul (amplitude_integrable u).aestronglyMeasurable) ?_
  filter_upwards with ξ
  simp only [norm_mul, wave_norm, one_mul, le_refl]

theorem realise_continuous (u : Coeff) : Continuous (realise u) := by
  refine continuous_of_dominated (F := fun x ξ => wave ξ x * amplitude u ξ)
    (fun x => (synthesis_integrable u x).aestronglyMeasurable) ?_
    (amplitude_integrable u).norm ?_
  · intro x
    filter_upwards with ξ
    simp only [norm_mul, wave_norm, one_mul, le_refl]
  · filter_upwards with ξ
    unfold wave
    fun_prop

theorem realise_bound (u : Coeff) (x : ℂ) : ‖realise u x‖ ≤ capCost * ‖u‖ := by
  unfold realise
  apply le_trans _ (weighted_mass u).2
  apply norm_integral_le_of_norm_le (weighted_mass u).1
  filter_upwards with ξ
  rw [norm_mul, wave_norm, one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (half_one ξ)

theorem realise_add (u v : Coeff) (x : ℂ) :
    realise (u+v) x = realise u x + realise v x := by
  unfold realise
  rw [← integral_add (synthesis_integrable u x) (synthesis_integrable v x)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u v] with ξ hξ
  simp only [amplitude, hξ, Pi.add_apply, mul_add]

theorem realise_smul (c : ℂ) (u : Coeff) (x : ℂ) :
    realise (c • u) x = c * realise u x := by
  unfold realise
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c u] with ξ hξ
  simp only [amplitude, hξ, Pi.smul_apply, smul_eq_mul]
  ring

abbrev diskMeasure := (volume : Measure ℂ).restrict (Metric.ball 0 1)

/-- C. Proposition 3.3, lines 673–702. A single Fubini interchange.
Both uses below come with an explicit integrable product majorant. -/
theorem swap {q : ℂ → ℂ} (hq : Integrable q diskMeasure) (u : Coeff) :
    (∫ x, q x * realise u x ∂diskMeasure) =
      ∫ ξ : ℂ, amplitude u ξ * (∫ x, q x * wave ξ x ∂diskMeasure) := by
  let g := fun x ξ : ℂ => q x * (wave ξ x * amplitude u ξ)
  have hj : Continuous (fun p : ℂ × ℂ => wave p.2 p.1) := by unfold wave; fun_prop
  have ha := amplitude_integrable u
  have hi : Integrable (Function.uncurry g) (diskMeasure.prod volume) := by
    refine (hq.norm.mul_prod ha.norm).mono'
      (hq.aestronglyMeasurable.comp_fst.mul
        (hj.aestronglyMeasurable.mul ha.aestronglyMeasurable.comp_snd)) ?_
    filter_upwards with p
    simp [Function.uncurry, g, norm_mul, wave_norm]
  calc
    _ = ∫ x, ∫ ξ, g x ξ ∂volume ∂diskMeasure := by
      apply integral_congr_ae
      filter_upwards with x
      rw [realise, ← integral_const_mul]
    _ = ∫ ξ, ∫ x, g x ξ ∂diskMeasure ∂volume := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      dsimp [g]
      ring

/-- C. Formula at line 666 with a sum frequency. Complex bilinearity
rather than a Hermitian pairing gives ξ + η in this equation. -/
theorem wave_pair (a b : Medium) (ξ η : ℂ) :
    (∫ x, diskContrast a b x * wave ξ x * wave η x ∂diskMeasure) =
      (turn : ℂ) * mediumProfile a b (ξ + η) := by
  have hturn : (turn : ℂ) = 2 * Real.pi := by simp [turn]
  have hne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  rw [← disk_profile, angularFourier, hturn, mul_inv_cancel_left₀ hne]
  apply integral_congr_ae
  filter_upwards with x
  change _ = wave (ξ+η) x * diskContrast a b x
  rw [wave_add]
  ring

def dualMass (f : ℂ → ℂ) (ξ : ℂ) := ‖f ξ‖ / halfW ξ

theorem dualMass_sq (f : ℂ → ℂ) (ξ : ℂ) :
    dualMass f ξ ^ 2 = negativeDensity f ξ := by
  rw [dualMass, div_pow, halfW, Real.sq_sqrt (wpos ξ).le, div_eq_mul_inv,
    mul_comm, negativeDensity, Helmholtz.Nontrapping.density]

theorem dualMass_nonneg (f : ℂ → ℂ) (ξ : ℂ) : 0 ≤ dualMass f ξ :=
  div_nonneg (norm_nonneg _) (half_pos _).le

/-- C. Translation on the full plane costs exactly one. No pointwise
assumption is made about the decay of the contrast profile. -/
theorem translated_cauchy (a b : Medium) (ξ : ℂ) (v : Coeff) :
    Integrable (fun η => dualMass (mediumProfile a b) (ξ+η) * ‖v η‖) ∧
    (∫ η, dualMass (mediumProfile a b) (ξ+η) * ‖v η‖) ≤
      negativeNorm (mediumProfile a b) * ‖v‖ := by
  have hw : Continuous W := by unfold Helmholtz.Nontrapping.weight; fun_prop
  have hc : Continuous (dualMass (mediumProfile a b)) :=
    (profile_continuous a b).norm.div hw.sqrt (fun x => (half_pos x).ne')
  have hm : MemLp (dualMass (mediumProfile a b)) 2 volume := by
    rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    simp_rw [dualMass_sq]
    exact negative_integrable (profile_continuous a b) (medium_plancherel a b).1
  have ht : MemLp (fun η => dualMass (mediumProfile a b) (ξ+η)) 2 volume :=
    hm.comp_measurePreserving (measurePreserving_add_left (volume : Measure ℂ) ξ)
  have he := cauchy ht v
  simp_rw [dualMass_sq, integral_add_left_eq_self (negativeDensity (mediumProfile a b)) ξ] at he
  exact he

theorem turn_pos : 0 < turn := by unfold turn; positivity

theorem point_bound (f : ℂ → ℂ) (ξ η : ℂ) (v : Coeff) :
    ‖amplitude v η * ((turn : ℂ) * f (ξ+η))‖ ≤
      (turn * 2 * halfW ξ) * (dualMass f (ξ+η) * ‖v η‖) := by
  have h : ‖f (ξ+η)‖ = halfW (ξ+η) * dualMass f (ξ+η) := by
    rw [dualMass, mul_div_cancel₀ _ (half_pos _).ne']
  have ha : halfW η * ‖amplitude v η‖ ≤ ‖v η‖ := by
    rw [amplitude_eq]
    exact mul_le_of_le_one_left (norm_nonneg _) (cap_one η)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos turn_pos, h]
  have hd := dualMass_nonneg f (ξ+η)
  have ht := turn_pos
  have hp := half_pos ξ
  calc
    _ ≤ ‖amplitude v η‖ * (turn * (2 * halfW ξ * halfW η * dualMass f (ξ+η))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (half_add ξ η) hd) ht.le)
        (norm_nonneg _)
    _ = (turn * 2 * halfW ξ) *
        (dualMass f (ξ+η) * (halfW η * ‖amplitude v η‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hd) (by positivity)

/-- C. Proposition 3.3. The first integration is controlled by the
translated negative half norm of these very same two media. -/
theorem inner_bound (a b : Medium) (v : Coeff) (ξ : ℂ) :
    ‖∫ x, diskContrast a b x * wave ξ x * realise v x ∂diskMeasure‖ ≤
      (turn * 2 * halfW ξ) * (negativeNorm (mediumProfile a b) * ‖v‖) := by
  have hw : Continuous (wave ξ) := by unfold wave; fun_prop
  have hi : Integrable (fun x => diskContrast a b x * wave ξ x) diskMeasure :=
    (show Integrable (diskContrast a b) diskMeasure from disk_integrable a b).mul_bdd
      hw.aestronglyMeasurable (Eventually.of_forall fun x => (wave_norm ξ x).le)
  have hm := translated_cauchy a b ξ v
  have ht := turn_pos
  have hp := half_pos ξ
  rw [swap hi]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm.2
    (show 0 ≤ turn * 2 * halfW ξ by positivity))
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hm.1.const_mul (turn * 2 * halfW ξ))
  filter_upwards with η
  rw [wave_pair]
  exact point_bound _ ξ η v

def pair (a b : Medium) (u v : Coeff) :=
  ∫ x, diskContrast a b x * realise u x * realise v x ∂diskMeasure

theorem one_integrable (a b : Medium) (u : Coeff) :
    Integrable (fun x => diskContrast a b x * realise u x) diskMeasure :=
  (show Integrable (diskContrast a b) diskMeasure from disk_integrable a b).mul_bdd
    (realise_continuous u).aestronglyMeasurable (Eventually.of_forall (realise_bound u))

theorem pair_integrable (a b : Medium) (u v : Coeff) :
    Integrable (fun x => diskContrast a b x * realise u x * realise v x) diskMeasure :=
  (one_integrable a b u).mul_bdd (realise_continuous v).aestronglyMeasurable
    (Eventually.of_forall (realise_bound v))

theorem pair_comm (a b : Medium) (u v : Coeff) : pair a b u v = pair a b v u := by
  unfold pair
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- C. Proposition 3.3, lines 673–733. A universal constant times the
actual H^(-1/2) contrast norm. Both factor norms are on the whole plane. -/
theorem dual_bound (a b : Medium) (u v : Coeff) :
    ‖pair a b u v‖ ≤ dualCost * negativeNorm (mediumProfile a b) * ‖u‖ * ‖v‖ := by
  let Y := negativeNorm (mediumProfile a b)
  let B := turn * 2 * (Y * ‖v‖)
  have hB : 0 ≤ B := by unfold B Y negativeNorm turn; positivity
  rw [pair_comm, pair, swap (one_integrable a b v)]
  calc
    _ ≤ ∫ ξ, B * (halfW ξ * ‖amplitude u ξ‖) := by
      apply norm_integral_le_of_norm_le ((weighted_mass u).1.const_mul B)
      filter_upwards with ξ
      have he : (∫ x, diskContrast a b x * realise v x * wave ξ x ∂diskMeasure) =
          ∫ x, diskContrast a b x * wave ξ x * realise v x ∂diskMeasure := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      rw [norm_mul, he]
      refine le_trans (mul_le_mul_of_nonneg_left (inner_bound a b v ξ) (norm_nonneg _)) ?_
      exact le_of_eq (by unfold B Y; ring)
    _ = B * (∫ ξ, halfW ξ * ‖amplitude u ξ‖) := integral_const_mul _ _
    _ ≤ B * (capCost * ‖u‖) := mul_le_mul_of_nonneg_left (weighted_mass u).2 hB
    _ = _ := by unfold dualCost B Y; ring

theorem pair_add (a b : Medium) (u v w : Coeff) :
    pair a b (u+v) w = pair a b u w + pair a b v w := by
  unfold pair
  rw [← integral_add (pair_integrable a b u w) (pair_integrable a b v w)]
  apply integral_congr_ae
  filter_upwards with x
  rw [realise_add]
  ring

theorem pair_smul (a b : Medium) (c : ℂ) (u v : Coeff) :
    pair a b (c • u) v = c • pair a b u v := by
  unfold pair
  rw [smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [realise_smul]
  ring

def linearPair (a b : Medium) : Coeff →ₗ[ℂ] Coeff →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (pair a b) (pair_add a b) (pair_smul a b)
    (fun u v w => by rw [pair_comm, pair_add, pair_comm a b v u, pair_comm a b w u])
    (fun c u v => by rw [pair_comm, pair_smul, pair_comm a b v u])

def form (a b : Medium) : Coeff →L[ℂ] Coeff →L[ℂ] ℂ :=
  (linearPair a b).mkContinuous₂ (dualCost * negativeNorm (mediumProfile a b)) (dual_bound a b)

/-! Bridge to the manuscript's positive-sign inverse transform.
The hypothesis is exactly the weighted L² condition on the Fourier
transform of a whole-plane field after a cutoff has been applied. -/
def weighted (f : ℂ → ℂ) (ξ : ℂ) := (((W ξ)^2 : ℝ) : ℂ) * f ξ

def inverseField (f : ℂ → ℂ) (x : ℂ) :=
  (turn : ℂ)⁻¹ * ∫ ξ : ℂ, wave (-ξ) x * f ξ

def encode (f : ℂ → ℂ) (hf : MemLp (weighted f) 2 volume) : Coeff :=
  (turn : ℂ)⁻¹ • Lp.compMeasurePreserving Neg.neg
    (Measure.measurePreserving_neg (volume : Measure ℂ)) (hf.toLp _)

theorem weighted_cancel (f : ℂ → ℂ) (ξ : ℂ) :
    (((W ξ)^2 : ℝ) : ℂ)⁻¹ * weighted f ξ = f ξ := by
  have hn : (((W ξ)^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 2 (wpos ξ).ne')
  rw [weighted, inv_mul_cancel_left₀ hn]

theorem spectrum_integrable (f : ℂ → ℂ) (hf : MemLp (weighted f) 2 volume) :
    Integrable f := by
  apply (amplitude_integrable (hf.toLp _)).congr
  filter_upwards [hf.coeFn_toLp] with ξ hξ
  rw [amplitude, hξ, weighted_cancel]

/-- C. Line 666. The 2π factor is paid once per input field. -/
theorem encode_norm (f : ℂ → ℂ) (hf : MemLp (weighted f) 2 volume) :
    ‖encode f hf‖ = turn⁻¹ * ‖hf.toLp (weighted f)‖ := by
  rw [encode, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos turn_pos, Lp.norm_compMeasurePreserving]

/-- C. Lines 666 and 689. Reflection recovers the opposite sign
without changing the measure or conjugating either input field. -/
theorem realise_encode (f : ℂ → ℂ) (hf : MemLp (weighted f) 2 volume) (x : ℂ) :
    realise (encode f hf) x = inverseField f x := by
  rw [encode, realise_smul, inverseField, Lp.toLp_compMeasurePreserving]
  apply congrArg (fun z : ℂ => (turn : ℂ)⁻¹ * z)
  rw [← integral_neg_eq_self (fun ξ => wave (-ξ) x * f ξ) volume]
  unfold realise
  apply integral_congr_ae
  filter_upwards [(hf.comp_measurePreserving
    (Measure.measurePreserving_neg (volume : Measure ℂ))).coeFn_toLp] with ξ hξ
  have hw : W ξ = W (-ξ) := by simp [Helmholtz.Nontrapping.weight]
  rw [amplitude, hξ, Function.comp_apply, neg_neg, hw, weighted_cancel]

/-- C. Lines 689–701. The bound for the manuscript's inverse
transforms uses only the H² data weights and the actual contrast. -/
theorem inverse_pair_bound (a b : Medium) (f g : ℂ → ℂ)
    (hf : MemLp (weighted f) 2 volume) (hg : MemLp (weighted g) 2 volume) :
    ‖∫ x, diskContrast a b x * inverseField f x * inverseField g x ∂diskMeasure‖ ≤
      dualCost * negativeNorm (mediumProfile a b) *
        (turn⁻¹ * ‖hf.toLp _‖) * (turn⁻¹ * ‖hg.toLp _‖) := by
  have h := dual_bound a b (encode f hf) (encode g hg)
  simp only [pair, realise_encode, encode_norm] at h
  exact h

/-- C. Proposition 3.3, lines 673–733. The medium pair determines
the dual norm and the continuous bilinear map. Branch construction
and the volume and far-field identities remain explicit obligations. -/
theorem uniform_sobolev_ball {α K₀ A B T δ : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hk₀ : 0 < K₀)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 ≤ T) (hδ : 0 < δ) :
    ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (K : ℝ) (a b : Medium) (F : Forward)
        (L R : ℝ → Angle → Coeff) (U V : ℂ → ℂ → Coeff),
        K₀ ≤ K → IntegrableOn (mismatch F a b) (Icc (α*K) K) →
        Branch U (fun k => standard (L k)) α K A B T δ →
        Branch V (fun k => standard (R k)) α K A B T δ →
        (∀ ξ, SameDisk (realise (U ξ 0)) (H₁ ξ)) →
        (∀ ξ, SameDisk (realise (V ξ 0)) (H₂ ξ)) →
        (∀ k ∈ Icc (α*K) K, MemLp (L k) 2 σ ∧ MemLp (R k) 2 σ) →
        (∀ k ∈ Icc (α*K) K, ∃ (v w : ℝ → Helmholtz.Data.Plane → ℂ) (G : Helmholtz.Data.Plane → Helmholtz.Data.Plane → ℂ),
          (∀ x y, G x y = G y x) ∧ VolumeSolution k a v G ∧ VolumeSolution k b w G ∧
          KernelFinite k a b v w G ∧ represents k v (F a k) ∧ represents k w (F b k) ∧
          (∀ t, SameDisk (realise (onAngles (L k) t)) (fun x => field k v t (chart.symm x))) ∧
          (∀ t, SameDisk (realise (onAngles (R k) t)) (fun x => field k w t (chart.symm x)))) →
        FourierBallBound (halfBall (mediumProfile a b)) K
          (bandMean (mismatch F a b) (α*K) K) (negativeNorm (mediumProfile a b)) C₀ C c := by
  obtain ⟨C₀, C, c, h₀, h₁, h₂, h⟩ :=
    uniform_standard_ball (X := Coeff) hα hα' hk₀ ha hb dualCost_nonneg ht hδ
  refine ⟨C₀, C, c, h₀, h₁, h₂, ?_⟩
  intro K a b F L R U V hk hE left right hu hv hm sols
  exact h K a b F realise (form a b) L R U V (negativeNorm (mediumProfile a b))
    hk (Real.sqrt_nonneg _) hE left right hu hv (fun _ _ => rfl) (dual_bound a b) hm sols

#print axioms wpos
#print axioms half_one
#print axioms half_pos
#print axioms half_add
#print axioms cap_mem
#print axioms cap_one
#print axioms amplitude_eq
#print axioms dualCost_nonneg
#print axioms cauchy
#print axioms weighted_mass
#print axioms amplitude_integrable
#print axioms wave_norm
#print axioms wave_add
#print axioms synthesis_integrable
#print axioms realise_continuous
#print axioms realise_bound
#print axioms realise_add
#print axioms realise_smul
#print axioms swap
#print axioms wave_pair
#print axioms dualMass_sq
#print axioms dualMass_nonneg
#print axioms translated_cauchy
#print axioms turn_pos
#print axioms point_bound
#print axioms inner_bound
#print axioms one_integrable
#print axioms pair_integrable
#print axioms pair_comm
#print axioms dual_bound
#print axioms pair_add
#print axioms pair_smul
#print axioms weighted_cancel
#print axioms spectrum_integrable
#print axioms encode_norm
#print axioms realise_encode
#print axioms inverse_pair_bound
#print axioms uniform_sobolev_ball
end Helmholtz.Continuation.Original.Sobolev
end
