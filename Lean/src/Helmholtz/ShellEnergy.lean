import Mathlib
import Helmholtz.Nontrapping
import Helmholtz.FourierBall

/-!
# Spectral integrals for the two branches of Theorem 1.1

This file uses the same complex plane, angular-frequency convention and
halfBall as the continuation proof. The variable f is the Fourier
transform, not the physical-space contrast. All disk decompositions use
half-open radial shells; no boundary measure argument is needed.
-/
noncomputable section
namespace Helmholtz.Nontrapping

open MeasureTheory Metric Finset Helmholtz.Continuation

def weight (x : ℂ) := Real.sqrt (1 + ‖x‖ ^ 2)
def density (f : ℂ → ℂ) (x : ℂ) := ‖f x‖ ^ 2
def quarterDensity (f : ℂ → ℂ) (x : ℂ) := Real.sqrt (weight x) * density f x
def negativeDensity (f : ℂ → ℂ) (x : ℂ) := (weight x)⁻¹ * density f x
def priorDensity (s : ℝ) (f : ℂ → ℂ) (x : ℂ) := weight x ^ (2*s) * density f x

def shellSet (j : ℕ) : Set ℂ :=
  ball (0 : ℂ) ((2:ℝ)^(j+1)) \ ball (0 : ℂ) ((2:ℝ)^j)
def shellNorm (f : ℂ → ℂ) (j : ℕ) := Real.sqrt (∫ x in shellSet j, density f x)
def negativeNorm (f : ℂ → ℂ) := Real.sqrt (∫ x, negativeDensity f x)
def quarterNorm (f : ℂ → ℂ) (R : ℝ) :=
  Real.sqrt (∫ x in ball (0:ℂ) R, quarterDensity f x)

theorem weight_bounds (x : ℂ) : 1 ≤ weight x ∧ ‖x‖ ≤ weight x ∧ weight x ≤ 1 + ‖x‖ := by
  unfold weight
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ?_⟩
  · nlinarith [sq_nonneg ‖x‖]
  · linarith
  · exact ⟨by positivity, by nlinarith only [norm_nonneg x]⟩

theorem density_integrable {f : ℂ → ℂ} (hf : Continuous f) (R : ℝ) :
    IntegrableOn (density f) (closedBall (0:ℂ) R) := by
  have hc : Continuous (density f) := by unfold density; fun_prop
  exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem quarter_integrable {f : ℂ → ℂ} (hf : Continuous f) (R : ℝ) :
    IntegrableOn (quarterDensity f) (closedBall (0:ℂ) R) := by
  have hc : Continuous (quarterDensity f) := by unfold quarterDensity weight density; fun_prop
  exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem shell_measurable (j : ℕ) : MeasurableSet (shellSet j) :=
  by unfold shellSet; measurability

theorem shell_bounds {j : ℕ} {x : ℂ} (h : x ∈ shellSet j) :
    (2:ℝ)^j ≤ ‖x‖ ∧ ‖x‖ < (2:ℝ)^(j+1) := by
  simpa only [shellSet, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt, and_comm] using h

theorem shell_in_ball {j : ℕ} {R : ℝ} (h : (2:ℝ)^(j+1) ≤ R) :
    shellSet j ⊆ closedBall (0 : ℂ) R := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (shell_bounds hx).2.le.trans h

theorem shell_energy (f : ℂ → ℂ) (j : ℕ) :
    shellNorm f j ^ 2 = ∫ x in shellSet j, density f x :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- A shell below the half-derivative ball carries a gain of 2^{-j/2}. -/
theorem shell_from_half {f : ℂ → ℂ} (hf : Continuous f) {j : ℕ} {R : ℝ}
    (h : (2:ℝ)^(j+1) ≤ R) :
    Real.sqrt 2 ^ j * shellNorm f j ≤ halfBall f R := by
  have hi := (density_integrable hf R).mono_set (shell_in_ball h)
  have hh := halfEnergy_integrable f hf R
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), shell_energy, ← integral_const_mul]
  calc
    _ ≤ ∫ x in shellSet j, halfEnergy f x := by
      refine setIntegral_mono_on (hi.integrable.const_mul _) (hh.mono_set (shell_in_ball h))
        (shell_measurable j) ?_
      intro x hx
      exact mul_le_mul_of_nonneg_right
        ((shell_bounds hx).1.trans (weight_bounds x).2.1) (sq_nonneg ‖f x‖)
    _ ≤ _ := setIntegral_mono_set hh
      (Filter.Eventually.of_forall fun x => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      (Filter.Eventually.of_forall fun _ hx => shell_in_ball h hx)

/-- Exact decomposition into the unit ball and the first n annuli. -/
theorem disk_split (g : ℂ → ℝ)
    (hi : ∀ R : ℝ, IntegrableOn g (ball (0:ℂ) R)) (n : ℕ) :
    (∫ x in ball (0:ℂ) ((2:ℝ)^n), g x) =
      (∫ x in ball (0:ℂ) 1, g x) + ∑ j ∈ range n, ∫ x in shellSet j, g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : ball (0:ℂ) ((2:ℝ)^n) ⊆ ball (0:ℂ) ((2:ℝ)^(n+1)) :=
      Metric.ball_subset_ball (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
    have he : (∫ x in shellSet n, g x) =
        (∫ x in ball (0:ℂ) ((2:ℝ)^(n+1)), g x) -
          (∫ x in ball (0:ℂ) ((2:ℝ)^n), g x) :=
      setIntegral_sdiff measurableSet_ball (hi _) hsub
    rw [Finset.sum_range_succ, he, ← add_assoc, ← ih]
    ring

/-- The small ball in the quarter-derivative norm is controlled by the
half-derivative ball. -/
theorem quarter_from_half {f : ℂ → ℂ} (hf : Continuous f) {R : ℝ} (hR : 1 ≤ R) :
    (∫ x in ball (0:ℂ) 1, quarterDensity f x) ≤ halfBall f R ^ 2 := by
  have hsub : ball (0:ℂ) 1 ⊆ closedBall (0:ℂ) R :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR)
  have hi := halfEnergy_integrable f hf R
  have hn : ∀ x : ℂ, 0 ≤ halfEnergy f x :=
    fun _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  rw [halfBall, Real.sq_sqrt (integral_nonneg hn)]
  refine (setIntegral_mono_on ((quarter_integrable hf R).mono_set hsub)
    (hi.mono_set hsub) measurableSet_ball ?_).trans
      (setIntegral_mono_set hi (Filter.Eventually.of_forall hn)
        (Filter.Eventually.of_forall fun _ hx => hsub hx))
  intro x _
  have hw := (weight_bounds x).1
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hw, by change weight x ≤ weight x ^ 2; nlinarith [sq_nonneg (weight x-1)]⟩)
    (sq_nonneg ‖f x‖)

/-- Bound the fractional weight on the j-th annulus by 2·(√2)^j. -/
theorem quarter_shell {f : ℂ → ℂ} (hf : Continuous f) (j : ℕ) :
    (∫ x in shellSet j, quarterDensity f x) ≤
      2 * Real.sqrt 2 ^ j * shellNorm f j ^ 2 := by
  have hsub : shellSet j ⊆ closedBall (0:ℂ) ((2:ℝ)^(j+1)) := shell_in_ball le_rfl
  have hi := (density_integrable hf _).mono_set hsub
  rw [shell_energy, ← integral_const_mul]
  refine setIntegral_mono_on ((quarter_integrable hf _).mono_set hsub)
    (hi.integrable.const_mul _) (shell_measurable j) ?_
  intro x hx
  have hw : Real.sqrt (weight x) ≤ 2 * Real.sqrt 2 ^ j := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hr : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hupper := (shell_bounds hx).2
    rw [pow_succ] at hupper
    linarith only [(weight_bounds x).2.2, hr, hupper]
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg ‖f x‖)

/-- The precise split used by direct_shells, now from the integral
definitions. X denotes an open ball, hence the last shell is half-open. -/
theorem quarter_split {f : ℂ → ℂ} (hf : Continuous f) {R W A : ℝ}
    (hR : 1 ≤ R) (hA : 2 ≤ A) (hsmall : halfBall f R ≤ Real.sqrt A * W) (k : ℕ) :
    quarterNorm f ((2:ℝ)^(k+1)) ^ 2 ≤ A * W ^ 2 +
      A * ∑ j ∈ range (k+1), Real.sqrt 2 ^ j * shellNorm f j ^ 2 := by
  have hball := pow_le_pow_left₀ (show 0 ≤ halfBall f R from Real.sqrt_nonneg _) hsmall 2
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ A by linarith)] at hball
  have hi (r : ℝ) : IntegrableOn (quarterDensity f) (ball (0:ℂ) r) :=
    (quarter_integrable hf r).mono_set Metric.ball_subset_closedBall
  have hn : ∀ x : ℂ, 0 ≤ quarterDensity f x :=
    fun _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  rw [quarterNorm, Real.sq_sqrt (integral_nonneg hn), disk_split _ hi, Finset.mul_sum]
  refine add_le_add ((quarter_from_half hf hR).trans hball) (Finset.sum_le_sum ?_)
  intro j _
  refine (quarter_shell hf j).trans ?_
  rw [← mul_assoc A]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (by positivity)) (sq_nonneg _)

#print axioms weight_bounds
#print axioms density_integrable
#print axioms quarter_integrable
#print axioms shell_measurable
#print axioms shell_bounds
#print axioms shell_in_ball
#print axioms shell_energy
#print axioms shell_from_half
#print axioms disk_split
#print axioms quarter_from_half
#print axioms quarter_shell
#print axioms quarter_split

theorem negative_nonneg (f : ℂ → ℂ) (x : ℂ) : 0 ≤ negativeDensity f x :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)

theorem quarter_seed {f : ℂ → ℂ} (hf : Continuous f)
    (hi : Integrable (negativeDensity f)) (k : ℕ) :
    quarterNorm f ((2:ℝ)^(k+1)) ^ 2 ≤ (2 * Real.sqrt 2) *
      (rootFour ^ 6) ^ (k+1) * negativeNorm f ^ 2 := by
  let R := (2:ℝ)^(k+1)
  let A := 2 * R * Real.sqrt (2 * R)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR0 := zero_lt_one.trans_le hR
  have hA : 0 ≤ A := by unfold A; positivity
  have hid : A = 2 * Real.sqrt 2 * (rootFour ^ 6) ^ (k+1) := by
    have hr : rootFour ^ 6 = 2 * Real.sqrt 2 := by
      rw [show (6 : ℕ) = 4 + 2 by decide, pow_add, rootFour_four, rootFour_sq]
    have hpow : Real.sqrt ((2:ℝ)^(k+1)) = Real.sqrt 2 ^ (k+1) := by
      calc
        _ = Real.sqrt ((Real.sqrt 2 ^ (k+1)) ^ 2) := by
          rw [← pow_mul, Nat.mul_comm (k+1) 2, pow_mul,
            Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        _ = _ := Real.sqrt_sq (by positivity)
    unfold A R
    rw [hr, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      hpow, mul_pow]
    ring
  have hq (x : ℂ) (hx : x ∈ ball (0:ℂ) R) :
      quarterDensity f x ≤ A * negativeDensity f x := by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hw : weight x ≤ 2 * R := by linarith only [(weight_bounds x).2.2, hR, hx]
    have hw0 := zero_lt_one.trans_le (weight_bounds x).1
    have hmul : Real.sqrt (weight x) * weight x ≤ A := by
      unfold A
      rw [mul_comm (2*R)]
      exact mul_le_mul (Real.sqrt_le_sqrt hw) hw hw0.le (Real.sqrt_nonneg _)
    have hdiv : Real.sqrt (weight x) ≤ A * (weight x)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hw0).mpr hmul
    unfold quarterDensity negativeDensity
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  have hn : ∀ x : ℂ, 0 ≤ quarterDensity f x :=
    fun _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  rw [quarterNorm, Real.sq_sqrt (integral_nonneg hn), negativeNorm,
    Real.sq_sqrt (integral_nonneg (negative_nonneg f)), ← hid]
  calc
    _ ≤ ∫ x in ball (0:ℂ) R, A * negativeDensity f x :=
      setIntegral_mono_on ((quarter_integrable hf R).mono_set Metric.ball_subset_closedBall)
        (hi.const_mul A).integrableOn measurableSet_ball hq
    _ ≤ ∫ x : ℂ, A * negativeDensity f x :=
      setIntegral_le_integral (hi.const_mul A)
        (Filter.Eventually.of_forall fun x => mul_nonneg hA (negative_nonneg f x))
    _ = _ := integral_const_mul _ _

/-- Large-frequency comparison at each point, with exponent s + 1/2. -/
theorem negative_vs_prior (f : ℂ → ℂ) {R s : ℝ} (hr : 0 < R) (hs : 0 ≤ s)
    (x : ℂ) (hx : R ≤ ‖x‖) :
    negativeDensity f x ≤ (R ^ (-(s + 1/2))) ^ 2 * priorDensity s f x := by
  have hw := zero_lt_one.trans_le (weight_bounds x).1
  have hc := Real.rpow_le_rpow hr.le (hx.trans (weight_bounds x).2.1)
    (show 0 ≤ 2*s+1 by linarith)
  have hmul : (weight x)⁻¹ ≤ (R ^ (-(s + 1/2))) ^ 2 * weight x ^ (2*s) := by
    have he : (R ^ (-(s + 1/2))) ^ 2 = (R ^ (2*s+1))⁻¹ := by
      have hexp : -(s+1/2) * ((2:ℕ):ℝ) = -(2*s+1) := by norm_num; ring
      rw [← Real.rpow_mul_natCast hr.le, hexp, Real.rpow_neg hr.le]
    rw [he, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    rw [Real.rpow_add hw, Real.rpow_one] at hc
    exact (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hw.le)).trans_eq
      (by field_simp)
  unfold negativeDensity priorDensity
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)

/-- Recover the full H^{-1/2} norm by adding the discarded high tail to
a half-derivative ball, as needed for lines 1366 and 1410. -/
theorem negative_ball_tail {f : ℂ → ℂ} (hf : Continuous f) {R s P : ℝ}
    (hr : 0 < R) (hs : 0 ≤ s) (hp : 0 ≤ P)
    (hi : Integrable (negativeDensity f)) (hj : Integrable (priorDensity s f))
    (hprior : (∫ x, priorDensity s f x) ≤ P ^ 2) :
    negativeNorm f ≤ halfBall f R + P * R ^ (-(s + 1/2)) := by
  let B := closedBall (0:ℂ) R
  let t := R ^ (-(s + 1/2))
  have ht : 0 ≤ t := by unfold t; positivity
  have hb : MeasurableSet B := measurableSet_closedBall
  have hlow : (∫ x in B, negativeDensity f x) ≤ halfBall f R ^ 2 := by
    have hn : ∀ x : ℂ, 0 ≤ halfEnergy f x :=
      fun _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    rw [halfBall, Real.sq_sqrt (integral_nonneg hn)]
    refine setIntegral_mono_on hi.integrableOn (halfEnergy_integrable f hf R) hb ?_
    intro x _
    have hw := (weight_bounds x).1
    exact mul_le_mul_of_nonneg_right
      ((inv_le_one_of_one_le₀ hw).trans hw) (sq_nonneg ‖f x‖)
  have hhigh : (∫ x in Bᶜ, negativeDensity f x) ≤ (P*t)^2 := by
    calc
      _ ≤ ∫ x in Bᶜ, t^2 * priorDensity s f x := by
        refine setIntegral_mono_on hi.integrableOn ((hj.const_mul _).integrableOn) hb.compl ?_
        intro x hx
        have hx' : R < ‖x‖ := by
          simpa only [B, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hx
        exact negative_vs_prior f hr hs x hx'.le
      _ ≤ ∫ x, t^2 * priorDensity s f x := by
        refine setIntegral_le_integral (hj.const_mul _) (Filter.Eventually.of_forall ?_)
        intro x
        exact mul_nonneg (sq_nonneg _) (mul_nonneg
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _))
      _ = t^2 * ∫ x, priorDensity s f x := integral_const_mul _ _
      _ ≤ t^2 * P^2 := mul_le_mul_of_nonneg_left hprior (sq_nonneg _)
      _ = _ := by ring
  have hn : 0 ≤ halfBall f R := Real.sqrt_nonneg _
  change negativeNorm f ≤ halfBall f R + P * t
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [← integral_add_compl hb hi]
  nlinarith only [hlow, hhigh, mul_nonneg hn (mul_nonneg hp ht)]

#print axioms negative_nonneg
#print axioms quarter_seed
#print axioms negative_vs_prior
#print axioms negative_ball_tail

/-- Convert the low half-ball into both low-shell and split estimates
needed by the real-band bootstrap. -/
theorem low_of_half {f : ℂ → ℂ} (hf : Continuous f) {W A : ℝ} {J : ℕ}
    (hA : 2 ≤ A) (h : halfBall f ((2:ℝ)^J) ≤ Real.sqrt A * W) :
    (∀ j < J, Real.sqrt 2 ^ j * shellNorm f j ≤ Real.sqrt A * W) ∧
    (∀ k : ℕ, quarterNorm f ((2:ℝ)^(k+1)) ^ 2 ≤ A * W ^ 2 +
      A * ∑ j ∈ range (k+1), Real.sqrt 2 ^ j * shellNorm f j ^ 2) := by
  refine ⟨?_, quarter_split hf (one_le_pow₀ (by norm_num)) hA h⟩
  intro j hj
  exact (shell_from_half hf (pow_le_pow_right₀ (by norm_num) hj)).trans h

/-- Constructor for the large-Q branch using the actual Fourier integrals.
The high-tail constant is computed from the prior and the cutoff proportion. -/
theorem large_from_half {f : ℂ → ℂ} (hf : Continuous f) {s Q c P A d H : ℝ}
    (hc : 0 < c) (hq : 0 < Q) (hs : 0 ≤ s) (hp : 0 ≤ P) (ha : 0 ≤ A)
    (hd : 0 < d) (hi : Integrable (negativeDensity f))
    (hj : Integrable (priorDensity s f)) (hprior : (∫ x, priorDensity s f x) ≤ P ^ 2)
    (hsmall : halfBall f (2*c*Q) ≤ A * Real.exp (-(d*Q)))
    (hbudget : A * (3/d)^3 + P * (2*c) ^ (-(s + 1/2)) ≤ H) :
    Nonempty (LargeInput s c H Q (negativeNorm f) (shellNorm f)) := by
  refine ⟨⟨halfBall f (2*c*Q), A, d, P * (2*c) ^ (-(s+1/2)), ha, hd, by positivity,
    hsmall, ?_, ?_, hbudget⟩⟩
  · intro j hj'
    refine shell_from_half hf ?_
    rw [pow_succ]
    linarith only [hj']
  · have hlow := negative_ball_tail hf (show 0 < 2*c*Q by positivity) hs hp hi hj hprior
    rw [Real.mul_rpow (show 0 ≤ 2*c by positivity) hq.le, ← mul_assoc P] at hlow
    exact hlow

/-- A genuine link from Proposition 3.3, via Corollary 3.1, to the
large-radius annulus bound in Theorem 1.1. Constants precede f and K. -/
theorem large_of_continuation {K₀ C₀ C a Y₀ P s : ℝ}
    (hk₀ : 0 < K₀) (hc₀ : 0 ≤ C₀) (hC : 0 < C)
    (ha : 0 < a) (hy₀ : 0 ≤ Y₀) (hp : 0 ≤ P) (hs : 0 ≤ s) (hs' : s ≤ 5/2) :
    ∃ β c H : ℝ, 1 < β ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ H ∧
      ∀ (K δ δE D : ℝ) (f : ℂ → ℂ),
        K₀ ≤ K → 0 < δ → δE ≤ δ → 0 ≤ D → Continuous f →
        Integrable (negativeDensity f) → negativeNorm f ≤ Y₀ →
        Integrable (priorDensity s f) → (∫ x, priorDensity s f x) ≤ P ^ 2 →
        FourierBallBound (halfBall f) K δE (negativeNorm f) C₀ C a →
        β*K ≤ Helmholtz2D.Radius.radius K δ → 1 ≤ Helmholtz2D.Radius.radius K δ →
        Annular s c H (Helmholtz2D.Radius.radius K δ) D (negativeNorm f) (shellNorm f) := by
  obtain ⟨β, c₀, d, A, hb, hc₀', hd, hA, hsmall⟩ :=
    corollary_small hk₀ hc₀ hC ha hy₀
  let c := min c₀ 1
  have hc : 0 < c := lt_min hc₀' zero_lt_one
  let H := max 1 (A * (3/d)^3 + P * (2*c) ^ (-(s + 1/2)))
  have hH : 1 ≤ H := le_max_left _ _
  refine ⟨β, c, H, hb, hc, min_le_right _ _, hH, ?_⟩
  intro K δ δE D f hk hδ he hd' hf hi hy hj hprior hball hbig hq
  let Q := Helmholtz2D.Radius.radius K δ
  have hQ : 0 < Q := zero_lt_one.trans_le hq
  have hsm := hsmall K δ δE (negativeNorm f) (halfBall f) hk hδ he hy
    (fun _ _ _ h => halfBall_mono hf h) hball hbig
  have hr : 2*c*Q ≤ 2*c₀*Q := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hQ.le
  have hbgt : A * (3/d)^3 + P * (2*c) ^ (-(s + 1/2)) ≤ H := le_max_right _ _
  obtain ⟨src⟩ := large_from_half hf hc hQ hs hp hA.le hd hi hj hprior
    ((halfBall_mono hf hr).trans hsm) hbgt
  exact large_annular src hd' hq (zero_le_one.trans hH) (by linarith only [hs'])

#print axioms low_of_half
#print axioms large_from_half
#print axioms large_of_continuation

/-- On the high shells the squared H^{-1/2} weight is bounded by 2^{-j}. -/
theorem negative_shell {f : ℂ → ℂ} (hf : Continuous f)
    (hi : Integrable (negativeDensity f)) (j : ℕ) :
    (∫ x in shellSet j, negativeDensity f x) ≤
      (1/2:ℝ)^j * shellNorm f j ^ 2 := by
  have hsub : shellSet j ⊆ closedBall (0:ℂ) ((2:ℝ)^(j+1)) := shell_in_ball le_rfl
  have hd := (density_integrable hf _).mono_set hsub
  rw [shell_energy, ← integral_const_mul]
  refine setIntegral_mono_on hi.integrableOn (hd.integrable.const_mul _)
    (shell_measurable j) ?_
  intro x hx
  have hw := zero_lt_one.trans_le (weight_bounds x).1
  have he : (weight x)⁻¹ ≤ (1/2:ℝ)^j := by
    rw [div_pow, one_pow, one_div]
    exact (inv_le_inv₀ hw (by positivity)).mpr
      ((shell_bounds hx).1.trans (weight_bounds x).2.1)
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

/-- Add an arbitrary finite number of middle shells to the first ball.
No geometric-series estimate is used yet. -/
theorem middle_negative {f : ℂ → ℂ} (hf : Continuous f)
    (hi : Integrable (negativeDensity f)) (J n : ℕ) :
    (∫ x in ball (0:ℂ) ((2:ℝ)^(J+n)), negativeDensity f x) ≤
      halfBall f ((2:ℝ)^J) ^ 2 +
        ∑ i ∈ range n, (1/2:ℝ)^(J+i) * shellNorm f (J+i) ^ 2 := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    have hh := halfEnergy_integrable f hf ((2:ℝ)^J)
    have hn : ∀ x : ℂ, 0 ≤ halfEnergy f x :=
      fun _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    rw [halfBall, Real.sq_sqrt (integral_nonneg hn)]
    refine (setIntegral_mono_on hi.integrableOn (hh.mono_set Metric.ball_subset_closedBall)
      measurableSet_ball ?_).trans
        (setIntegral_mono_set hh (Filter.Eventually.of_forall hn)
          (Filter.Eventually.of_forall fun _ hx => Metric.ball_subset_closedBall hx))
    intro x _
    have hw := (weight_bounds x).1
    exact mul_le_mul_of_nonneg_right
      ((inv_le_one_of_one_le₀ hw).trans hw) (sq_nonneg ‖f x‖)
  | succ n ih =>
    have hsub : ball (0:ℂ) ((2:ℝ)^(J+n)) ⊆ ball (0:ℂ) ((2:ℝ)^(J+n+1)) :=
      Metric.ball_subset_ball (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
    have he := negative_shell hf hi (J+n)
    rw [shellSet, setIntegral_sdiff measurableSet_ball hi.integrableOn hsub] at he
    rw [Finset.sum_range_succ]
    change (∫ x in ball (0:ℂ) ((2:ℝ)^(J+n+1)), negativeDensity f x) ≤ _
    linarith only [ih, he]

/-- Three-way decomposition used in the absorption argument at line 1399. -/
theorem negative_three {f : ℂ → ℂ} (hf : Continuous f) {s P : ℝ}
    (hs : 0 ≤ s) (hp : 0 ≤ P) (hi : Integrable (negativeDensity f))
    (hj : Integrable (priorDensity s f)) (hprior : (∫ x, priorDensity s f x) ≤ P ^ 2)
    (J n : ℕ) :
    negativeNorm f ≤ halfBall f ((2:ℝ)^J) +
      Real.sqrt (∑ i ∈ range n, (1/2:ℝ)^(J+i) * shellNorm f (J+i) ^ 2) +
      P * ((2:ℝ)^(J+n)) ^ (-(s + 1/2)) := by
  let R := (2:ℝ)^(J+n)
  let B := ball (0:ℂ) R
  let t := R ^ (-(s + 1/2))
  let X := halfBall f ((2:ℝ)^J)
  let M := ∑ i ∈ range n, (1/2:ℝ)^(J+i) * shellNorm f (J+i) ^ 2
  have hR : 0 < R := by unfold R; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have hx : 0 ≤ X := Real.sqrt_nonneg _
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have hb : MeasurableSet B := measurableSet_ball
  have hlow : (∫ x in B, negativeDensity f x) ≤ X ^ 2 + M := middle_negative hf hi J n
  have hhigh : (∫ x in Bᶜ, negativeDensity f x) ≤ (P*t)^2 := by
    calc
      _ ≤ ∫ x in Bᶜ, t^2 * priorDensity s f x := by
        refine setIntegral_mono_on hi.integrableOn (hj.const_mul _).integrableOn hb.compl ?_
        intro x hx'
        have hr : R ≤ ‖x‖ := by
          simpa only [B, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hx'
        exact negative_vs_prior f hR hs x hr
      _ ≤ ∫ x, t^2 * priorDensity s f x := by
        refine setIntegral_le_integral (hj.const_mul _) (Filter.Eventually.of_forall ?_)
        intro x
        exact mul_nonneg (sq_nonneg _) (mul_nonneg
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _))
      _ = t^2 * ∫ x, priorDensity s f x := integral_const_mul _ _
      _ ≤ t^2 * P^2 := mul_le_mul_of_nonneg_left hprior (sq_nonneg _)
      _ = _ := by ring
  change negativeNorm f ≤ X + Real.sqrt M + P*t
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [← integral_add_compl hb hi]
  nlinarith only [hlow, hhigh, Real.sq_sqrt hm,
    mul_nonneg hx (Real.sqrt_nonneg M), mul_nonneg hx (mul_nonneg hp ht),
    mul_nonneg (Real.sqrt_nonneg M) (mul_nonneg hp ht)]

/-- Raw frequency data for the direct branch, before any shell estimates
are assumed. The a priori Hˢ bound appears only as an integral. -/
structure SpectralDirect (f : ℂ → ℂ) (s c H K β D : ℝ) (J d N n : ℕ) where
  A : ℝ
  Λ₀ : ℝ
  P : ℝ
  u : ℝ
  T₀ : ℝ
  hA : 2 ≤ A
  hΛ : 0 ≤ Λ₀
  hp : 0 ≤ P
  hu : 0 ≤ u
  hT₀ : 0 ≤ T₀
  covered : ∀ i < n, J+i + 5*d ≤ N
  measurements : RealMeasurements K D (negativeNorm f) A Λ₀ J d N
    (fun k => quarterNorm f ((2:ℝ)^(k+1))) (shellNorm f)
  smallBall : halfBall f ((2:ℝ)^J) ≤ Λ₀ * D + u * negativeNorm f
  prior : (∫ x, priorDensity s f x) ≤ P ^ 2
  tail : P * ((2:ℝ)^(J+n)) ^ (-(s + 1/2)) ≤ T₀ * K ^ (-(s + 1/2))
  small : u + leakage A (2 * Real.sqrt 2) 1 d J ≤ 1/2
  budget : (1 + Real.sqrt (shellCost A (2 * Real.sqrt 2) d)) *
    (4 * Λ₀ + 2 * (T₀ * β ^ (s + 1/2))) ≤ H

/-- Real-band counterpart of large_of_continuation. This uses the actual
energy integrals in all entries of DirectInput, including the middle
shells, seed and split. -/
theorem direct_of_spectral {f : ℂ → ℂ} (hf : Continuous f)
    {s c H K β D Q : ℝ} {J d N n : ℕ}
    (hi : Integrable (negativeDensity f)) (hj : Integrable (priorDensity s f))
    (hs : 0 ≤ s) (hd : 0 ≤ D) (hk : 0 < K) (hq : 0 < Q)
    (hb : 0 < β) (hcap : Q < β*K)
    (radius : ∀ j : ℕ, (2:ℝ)^j ≤ c*Q → j + 5*d ≤ N)
    (p : SpectralDirect f s c H K β D J d N n) :
    Annular s c H Q D (negativeNorm f) (shellNorm f) := by
  have hy : 0 ≤ negativeNorm f := Real.sqrt_nonneg _
  have hA0 : 0 ≤ p.A := by linarith only [p.hA]
  have hΛ := p.hΛ
  have hleak : 0 ≤ leakage p.A (2 * Real.sqrt 2) 1 d J := by
    unfold leakage
    positivity
  have hu : p.u ≤ 1 := by linarith only [hleak, p.small]
  have hw : 0 ≤ p.Λ₀ * D + negativeNorm f := by positivity
  have hsmall : halfBall f ((2:ℝ)^J) ≤ Real.sqrt p.A * (p.Λ₀ * D + negativeNorm f) := by
    refine p.smallBall.trans ((add_le_add le_rfl (mul_le_of_le_one_left hy hu)).trans ?_)
    exact le_mul_of_one_le_left hw (Real.le_sqrt_of_sq_le (by linarith only [p.hA]))
  obtain ⟨low, split⟩ := low_of_half hf p.hA hsmall
  have hneg := negative_three hf hs p.hp hi hj p.prior J n
  have hinput : DirectInput s c H K β Q D (negativeNorm f) (shellNorm f) := by
    refine ⟨fun k => quarterNorm f ((2:ℝ)^(k+1)), J, d, N, n,
      p.A, 2 * Real.sqrt 2, 1, p.Λ₀, p.u, p.P * ((2:ℝ)^(J+n)) ^ (-(s + 1/2)), p.T₀,
      hA0, by positivity, zero_le_one, p.hΛ, p.hu, p.hT₀, radius, p.covered, low,
      p.measurements, fun k _ => split k, fun k _ => quarter_seed hf hi k, ?_,
      p.tail, p.small, p.budget⟩
    rw [one_mul]
    exact hneg.trans (add_le_add (add_le_add p.smallBall le_rfl) le_rfl)
  exact direct_annular hinput hd hy (fun _ => Real.sqrt_nonneg _)
    hk hq hb hcap (by linarith only [hs])

#print axioms negative_shell
#print axioms middle_negative
#print axioms negative_three
#print axioms direct_of_spectral

/-- Find the last shell under a positive spectral cutoff. If the cutoff
is below the unit ball, no shell is selected. -/
theorem dyadic_cover (r : ℝ) :
    ∃ n : ℕ, r ≤ (2:ℝ)^n ∧ ∀ j < n, (2:ℝ)^j ≤ r := by
  by_cases hr : 1 ≤ r
  · obtain ⟨m, hlo, hhi⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ) < 2)
    exact ⟨m+1, hhi.le, fun j hj =>
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ hj)).trans hlo⟩
  · exact ⟨0, by simpa using (le_of_not_ge hr), fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩

/-- Lines 1370–1402. A single starting threshold works for every κ.
It controls the lower edge of the window and both feedback coefficients.
The constants U and C here are fixed before Λ. -/
theorem starting_shells {a h₀ U C : ℝ} (ha : 0 < a) (hh : 0 < h₀)
    (hU : 0 ≤ U) (hC : 0 ≤ C) (A B : ℝ) (d : ℕ) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ κ : ℝ, 0 ≤ κ → ∃ J : ℕ,
      Λ * (1 + κ) ≤ (2:ℝ)^J ∧ (2:ℝ)^J ≤ 2 * Λ * (1 + κ) ∧
      (1/2:ℝ)^J < h₀ ∧ κ ≤ a / (1/2:ℝ)^J ∧
      U * Real.exp (-((2:ℝ)^J)) + leakage A B C d J ≤ 1/2 := by
  let W := C * Real.sqrt (2 * shellCost A B d)
  have hw : 0 ≤ W := mul_nonneg hC (Real.sqrt_nonneg _)
  let Λ := 1 + 1 / a + 1 / h₀ + 2 * (U + W)
  have ha' : 0 < 1 / a := by positivity
  have hh' : 0 < 1 / h₀ := by positivity
  have hΛ : 1 ≤ Λ := by unfold Λ; linarith
  refine ⟨Λ, hΛ, ?_⟩
  intro κ hκ
  have hΛ' := le_mul_of_one_le_right (zero_le_one.trans hΛ)
    (le_add_of_nonneg_right hκ : (1:ℝ) ≤ 1 + κ)
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near (hΛ.trans hΛ') (by norm_num : (1:ℝ) < 2)
  let J := m + 1
  have hx : 0 < (2:ℝ)^J := by positivity
  have hstart : Λ < (2:ℝ)^J := hΛ'.trans_lt hm'
  have hlow : κ / a ≤ (2:ℝ)^J := by
    have hla : 1 / a ≤ Λ := by unfold Λ; linarith
    calc
      _ = 1 / a * κ := by ring
      _ ≤ Λ * (1 + κ) := mul_le_mul hla (by linarith) hκ (zero_le_one.trans hΛ)
      _ ≤ _ := hm'.le
  refine ⟨J, hm'.le, ?_, ?_, ?_, ?_⟩
  · unfold J
    rw [pow_succ]
    linarith only [hm]
  · rw [div_pow, one_pow]
    have he : 1 / h₀ < (2:ℝ)^J := (show 1 / h₀ < Λ by unfold Λ; linarith).trans hstart
    exact (div_lt_iff₀ hx).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hh).mp he)
  · rw [div_pow, one_pow, div_div_eq_mul_div, div_one, mul_comm]
    exact (div_le_iff₀ ha).mp hlow
  · have hexp : Real.exp (-((2:ℝ)^J)) ≤ (1/2:ℝ)^J := by
      rw [Real.exp_neg, div_pow, one_pow, ← one_div]
      exact one_div_le_one_div_of_le hx
        (by linarith only [Real.add_one_le_exp ((2:ℝ)^J)])
    change _ + W * (1/2:ℝ)^J ≤ 1/2
    refine (add_le_add (mul_le_mul_of_nonneg_left hexp hU) le_rfl).trans ?_
    rw [← add_mul, div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ hx]
    unfold Λ at hstart
    linarith

/-- Given the five losses of d shells, choose the last usable index N
and the number n of terms in the middle sum. The construction also
covers J > N, in which case the middle sum is empty. -/
theorem terminal_shells {b K Q β c : ℝ} (hb : 0 < b) (hK : b ≤ K)
    (hc : 0 < c) (hkq : K ≤ Q) (hq : Q ≤ β*K) (J d : ℕ)
    (hbudget : c * β * (2:ℝ)^(5*d) * b ≤ 1) :
    ∃ N n : ℕ, b / (1/2:ℝ)^N ≤ K ∧
      (∀ j : ℕ, (2:ℝ)^j ≤ c*Q → j + 5*d ≤ N) ∧
      (∀ i < n, J+i + 5*d ≤ N) ∧ c*K ≤ (2:ℝ)^(J+n) := by
  have hk := hb.trans_le hK
  obtain ⟨N, hlo, hhi⟩ := exists_nat_pow_near ((one_le_div hb).mpr hK)
    (by norm_num : (1:ℝ) < 2)
  have hr (j : ℕ) (hj : (2:ℝ)^j ≤ c*Q) : j + 5*d ≤ N := by
    have hstep : (2:ℝ)^(j+5*d) ≤ K/b := by
      rw [pow_add, le_div_iff₀ hb]
      calc
        _ ≤ c * (β*K) * (2:ℝ)^(5*d) * b := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hj.trans (mul_le_mul_of_nonneg_left hq hc.le))
            (by positivity)) hb.le
        _ = c * β * (2:ℝ)^(5*d) * b * K := by ring
        _ ≤ K := mul_le_of_le_one_left hk.le hbudget
    by_contra! hbad
    exact (hstep.trans_lt hhi).not_ge (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_iff.mpr hbad))
  obtain ⟨m, hm, hsmall⟩ := dyadic_cover (c*Q)
  refine ⟨N, m-J, ?_, hr, fun i hi => hr _ (hsmall _ (by omega)), ?_⟩
  · rw [div_pow, one_pow, div_div_eq_mul_div, div_one, mul_comm]
    exact (le_div_iff₀ hb).mp hlo
  · exact (mul_le_mul_of_nonneg_left hkq hc.le).trans
      (hm.trans (pow_le_pow_right₀ (by norm_num) (by omega)))

#print axioms starting_shells
#print axioms terminal_shells

theorem unit_energy {f : ℂ → ℂ} (hf : Continuous f) (hi : Integrable (negativeDensity f)) :
    (∫ x in ball (0:ℂ) 1, density f x) ≤ 2 * negativeNorm f ^ 2 := by
  rw [negativeNorm, Real.sq_sqrt (integral_nonneg (negative_nonneg f)), ← integral_const_mul]
  refine (setIntegral_mono_on ((density_integrable hf 1).mono_set Metric.ball_subset_closedBall)
    (hi.const_mul 2).integrableOn measurableSet_ball ?_).trans
      (setIntegral_le_integral (hi.const_mul 2) (Filter.Eventually.of_forall
        fun x => mul_nonneg (by norm_num) (negative_nonneg f x)))
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hw := zero_lt_one.trans_le (weight_bounds x).1
  have hle : 1 ≤ 2 * (weight x)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hw, one_mul]
    linarith only [(weight_bounds x).2.2, hx]
  unfold negativeDensity
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) hle

theorem l2_tail {f : ℂ → ℂ} {s P R : ℝ} (hs : 0 ≤ s) (hr : 0 < R)
    (hi : Integrable (density f)) (hj : Integrable (priorDensity s f))
    (hprior : (∫ x, priorDensity s f x) ≤ P ^ 2) :
    (∫ x in (ball (0:ℂ) R)ᶜ, density f x) ≤ (P * R ^ (-s)) ^ 2 := by
  let t := R ^ (-s)
  have hw (x : ℂ) (hx : x ∈ (ball (0:ℂ) R)ᶜ) :
      density f x ≤ t ^ 2 * priorDensity s f x := by
    have hnorm : R ≤ ‖x‖ := by
      simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hpow : R ^ (2*s) ≤ weight x ^ (2*s) :=
      Real.rpow_le_rpow hr.le (hnorm.trans (weight_bounds x).2.1) (by positivity)
    have ht : t ^ 2 = (R ^ (2*s))⁻¹ := by
      have he : -s * ((2:ℕ):ℝ) = -(2*s) := by norm_num; ring
      unfold t
      rw [← Real.rpow_mul_natCast hr.le, he, Real.rpow_neg hr.le]
    have hmul : 1 ≤ t ^ 2 * weight x ^ (2*s) := by
      rw [ht, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
      exact hpow
    unfold priorDensity
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) hmul
  calc
    _ ≤ ∫ x in (ball (0:ℂ) R)ᶜ, t^2 * priorDensity s f x :=
      setIntegral_mono_on hi.integrableOn (hj.const_mul _).integrableOn
        measurableSet_ball.compl hw
    _ ≤ ∫ x, t^2 * priorDensity s f x := by
      refine setIntegral_le_integral (hj.const_mul _) (Filter.Eventually.of_forall ?_)
      intro x
      exact mul_nonneg (sq_nonneg _) (mul_nonneg
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _))
    _ = t^2 * ∫ x, priorDensity s f x := integral_const_mul _ _
    _ ≤ t^2 * P^2 := mul_le_mul_of_nonneg_left hprior (sq_nonneg _)
    _ = _ := by unfold t; ring

/-- The L² part of FourierSplit follows from Plancherel in the chosen
angular convention, the Sobolev prior and elementary cutoff geometry. -/
theorem spectral_l2 {f : ℂ → ℂ} (hf : Continuous f) {s P c Q H L : ℝ}
    (hs : 0 ≤ s) (hp : 0 ≤ P) (hc : 0 < c) (hq : 0 < Q)
    (hH : 2 ≤ H) (ht : P * c ^ (-s) ≤ H)
    (hi : Integrable (negativeDensity f)) (hd : Integrable (density f))
    (hj : Integrable (priorDensity s f)) (hprior : (∫ x, priorDensity s f x) ≤ P ^ 2)
    (plancherel : L ^ 2 = ∫ x, density f x) :
    ∃ n : ℕ, (∀ j < n, (2:ℝ)^j ≤ c*Q) ∧ L ^ 2 ≤ H ^ 2 *
      (negativeNorm f ^ 2 + (∑ j ∈ range n, shellNorm f j ^ 2) + (Q ^ (-s)) ^ 2) := by
  obtain ⟨n, hn, hwindow⟩ := dyadic_cover (c*Q)
  refine ⟨n, hwindow, ?_⟩
  have hH2 : 2 ≤ H ^ 2 := by nlinarith only [hH, sq_nonneg (H-2)]
  have hleft : (∫ x in ball (0:ℂ) 1, density f x) ≤ H ^ 2 * negativeNorm f ^ 2 :=
    (unit_energy hf hi).trans (mul_le_mul_of_nonneg_right hH2 (sq_nonneg _))
  have hmid : (∑ j ∈ range n, ∫ x in shellSet j, density f x) ≤
      H ^ 2 * ∑ j ∈ range n, shellNorm f j ^ 2 := by
    simp_rw [shell_energy]
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _) (by linarith only [hH2])
  have htail : P * ((2:ℝ)^n) ^ (-s) ≤ H * Q ^ (-s) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hc hq) hn (neg_nonpos.mpr hs)
    rw [Real.mul_rpow hc.le hq.le] at hpow
    refine (mul_le_mul_of_nonneg_left hpow hp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have hright := (l2_tail hs (show 0 < (2:ℝ)^n by positivity) hd hj hprior).trans
    (pow_le_pow_left₀ (by positivity) htail 2)
  rw [mul_pow H] at hright
  have hmeas : MeasurableSet (ball (0:ℂ) ((2:ℝ)^n)) := measurableSet_ball
  rw [plancherel, ← integral_add_compl hmeas hd,
    disk_split (density f) (fun _ => hd.integrableOn), mul_add, mul_add]
  exact add_le_add (add_le_add hleft hmid) hright

#print axioms dyadic_cover
#print axioms unit_energy
#print axioms l2_tail
#print axioms spectral_l2

end Helmholtz.Nontrapping
end
