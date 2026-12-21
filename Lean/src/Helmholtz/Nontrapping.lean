import Mathlib
import Helmholtz.ScaleIteration
import Helmholtz.Block
import Helmholtz.RealBand
import Helmholtz.Annuli
import Helmholtz.Balance

/-! Lines 1354–1428. Dyadic iteration and conditional assembly of Theorem 1.1. -/

noncomputable section
namespace Helmholtz.Nontrapping

open MeasureTheory Finset

section Dyadic

open Helmholtz2D.Annuli

/-- Geometric sum constant for j = 0, ..., n. The branch q = 1 will
always be excluded by hypothesis, as it would cost a logarithm. -/
def geomCost (q : ℝ) : ℝ := if q < 1 then 1 / (1 - q) else q / (q - 1)

theorem geomCost_pos {q : ℝ} (hq : q ≠ 1) : 0 < geomCost q := by
  unfold geomCost
  split_ifs with h
  · exact div_pos zero_lt_one (sub_pos.mpr h)
  · have h' : 1 < q := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hq)
    exact div_pos (zero_lt_one.trans h') (sub_pos.mpr h')

theorem geometric_step {q p : ℝ} (hq : 0 ≤ q) (he : q ≠ 1) (hp : 1 ≤ p)
    (hqp : q ≤ p) (n : ℕ) :
    ∑ j ∈ range (n+1), q ^ j ≤ geomCost q * p ^ n := by
  by_cases h : q < 1
  · rw [geomCost, if_pos h]
    exact (geometric_decay hq h _).trans
      (le_mul_of_one_le_right (div_nonneg zero_le_one (sub_nonneg.mpr h.le)) (one_le_pow₀ hp))
  · have h' : 1 < q := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)
    calc
      _ ≤ q ^ (n+1) / (q-1) := geometric_growth h' _
      _ = geomCost q * q ^ n := by rw [geomCost, if_neg h, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqp _) (geomCost_pos he).le

/-- Squared estimates. X n is X_{1/4}(2^(n+1)). F j denotes the Fourier
shell norm. Below J its bound is supplied by the small-ball estimate.
The integer d pays for the C₁ dilation in each invocation of
Proposition 4.1. See lines 1378–1391. -/
structure ShellData (r A W : ℝ) (d N : ℕ) (X F : ℕ → ℝ) : Prop where
  split : ∀ n, n ≤ N → X n ^ 2 ≤ A * W ^ 2 +
    A * ∑ j ∈ range (n+1), (r ^ 2) ^ j * F j ^ 2
  block : ∀ j, j + d ≤ N →
    F j ^ 2 ≤ A * ((r ^ 4)⁻¹) ^ j * (W ^ 2 + X (j+d) ^ 2)

def Growth (W B p : ℝ) (m N : ℕ) (X : ℕ → ℝ) : Prop :=
  ∀ n, n + m ≤ N → X n ^ 2 ≤ B * p ^ n * W ^ 2

def nextCost (A B p q : ℝ) (d : ℕ) : ℝ :=
  A + A * (A * (1 + B * p ^ d) * geomCost q)

/-- One substitution, with all constants and the loss of d shells retained.
The ratio q is p/r², and the next p' can be max(1,q). -/
theorem bootstrap_step {r A W B p q p' : ℝ} {d m N : ℕ} {X F : ℕ → ℝ}
    (hr : 1 < r) (hA : 0 ≤ A)
    (data : ShellData r A W d N X F) (hB : 0 ≤ B) (hp : 1 ≤ p)
    (hqp : q * r ^ 2 = p) (hq : 0 ≤ q) (he : q ≠ 1)
    (hp' : 1 ≤ p') (hnext : q ≤ p')
    (prior : Growth W B p m N X) :
    0 ≤ nextCost A B p q d ∧ Growth W (nextCost A B p q d) p' (d + m) N X := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc := geomCost_pos he
  have heq : r ^ 2 * (r ^ 4)⁻¹ * p = q := by
    rw [← hqp]
    field_simp <;> ring
  constructor
  · unfold nextCost
    positivity
  intro n hn
  let Z := A * (1 + B * p ^ d) * W ^ 2
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hterm (j : ℕ) (hj : j ∈ range (n+1)) :
      (r ^ 2) ^ j * F j ^ 2 ≤ Z * q ^ j := by
    have hjn := mem_range.mp hj
    have hx := prior (j+d) (by omega)
    have hw : W ^ 2 ≤ p ^ j * W ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hp)
    calc
      _ ≤ (r ^ 2) ^ j * (A * ((r ^ 4)⁻¹) ^ j *
          (W ^ 2 + X (j+d) ^ 2)) :=
        mul_le_mul_of_nonneg_left (data.block j (by omega)) (by positivity)
      _ ≤ (r ^ 2) ^ j * (A * ((r ^ 4)⁻¹) ^ j *
          (p ^ j * W ^ 2 + B * p ^ (j+d) * W ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hw hx) (by positivity)) (by positivity)
      _ = Z * (r ^ 2 * (r ^ 4)⁻¹ * p) ^ j := by
        unfold Z
        rw [pow_add, mul_pow, mul_pow]
        ring
      _ = Z * q ^ j := by rw [heq]
  have hs : ∑ j ∈ range (n+1), (r ^ 2) ^ j * F j ^ 2 ≤
      Z * (geomCost q * p' ^ n) := by
    calc
      _ ≤ ∑ j ∈ range (n+1), Z * q ^ j := Finset.sum_le_sum hterm
      _ = Z * ∑ j ∈ range (n+1), q ^ j := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (geometric_step hq he hp' hnext n) hZ
  calc
    _ ≤ _ := data.split n (by omega)
    _ ≤ A * W ^ 2 * p' ^ n + A * (Z * (geomCost q * p' ^ n)) :=
      add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp'))
        (mul_le_mul_of_nonneg_left hs hA)
    _ = _ := by unfold Z nextCost; ring

/-- Explicit constants for all four substitutions. -/
def finalCost (r A B : ℝ) (d : ℕ) : ℝ :=
  let B₁ := nextCost A B (r^7) (r^5) d
  let B₂ := nextCost A B₁ (r^5) (r^3) d
  let B₃ := nextCost A B₂ (r^3) r d
  nextCost A B₃ r r⁻¹ d

/-- The full four passes and the last substitution into the block bound.
r = 2^(1/4), so the exponents of X are 7/8, 5/8, 3/8, 1/8, 0.
The output cost depends only on r, A, B and d. In particular it does not
depend on N, the first shell J, or the data W. -/
theorem bootstrap_four {r A W B : ℝ} {d N : ℕ} {X F : ℕ → ℝ}
    (hr : 1 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) (data : ShellData r A W d N X F)
    (seed : Growth W B (r ^ 7) 0 N X) :
    0 ≤ finalCost r A B d ∧
    (∀ n, n + 4*d ≤ N → X n ^ 2 ≤ finalCost r A B d * W ^ 2) ∧
    (∀ j, j + 5*d ≤ N →
      F j ^ 2 ≤ A * (1 + finalCost r A B d) * ((r ^ 4)⁻¹) ^ j * W ^ 2) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h₇ : 1 < r ^ 7 := one_lt_pow₀ hr (by decide)
  have h₅ : 1 < r ^ 5 := one_lt_pow₀ hr (by decide)
  have h₃ : 1 < r ^ 3 := one_lt_pow₀ hr (by decide)
  have hi : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  obtain ⟨hc₁, g₁⟩ := bootstrap_step hr hA data hB h₇.le
    (show r ^ 5 * r ^ 2 = r ^ 7 by ring) (by positivity) h₅.ne'
    h₅.le le_rfl seed
  obtain ⟨hc₂, g₂⟩ := bootstrap_step hr hA data hc₁ h₅.le
    (show r ^ 3 * r ^ 2 = r ^ 5 by ring) (by positivity) h₃.ne'
    h₃.le le_rfl g₁
  obtain ⟨hc₃, g₃⟩ := bootstrap_step hr hA data hc₂ h₃.le
    (show r * r ^ 2 = r ^ 3 by ring) hr0.le hr.ne'
    hr.le le_rfl g₂
  obtain ⟨hc₄, g₄⟩ := bootstrap_step hr hA data hc₃ hr.le
    (show r⁻¹ * r ^ 2 = r by field_simp <;> ring) (by positivity) hi.ne
    (le_refl 1) hi.le g₃
  have hx (n : ℕ) (hn : n + 4*d ≤ N) : X n ^ 2 ≤ finalCost r A B d * W ^ 2 := by
    have h := g₄ n (by omega)
    rw [one_pow, mul_one] at h
    exact h
  refine ⟨hc₄, hx, ?_⟩
  intro j hj
  calc
    _ ≤ _ := data.block j (by omega)
    _ ≤ A * ((r ^ 4)⁻¹) ^ j * (W ^ 2 + finalCost r A B d * W ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (hx (j + d) (by omega))) (by positivity)
    _ = _ := by ring

/-- The prior bound with exponent 3/4 is weakened to 7/8 only at the
starting step to avoid the logarithmic case. The factor r⁶ accounts for
the extra dyadic factor in X n = X_{1/4}(2^(n+1)). -/
theorem seed_growth {r Y W B : ℝ} {N : ℕ} {X : ℕ → ℝ}
    (hr : 1 < r) (hB : 0 ≤ B) (hY : 0 ≤ Y) (hyw : Y ≤ W)
    (prior : ∀ n, n ≤ N → X n ^ 2 ≤ B * (r ^ 6) ^ (n+1) * Y ^ 2) :
    Growth W (B * r ^ 6) (r ^ 7) 0 N X := by
  intro n hn
  have hr0 := zero_lt_one.trans hr
  have hp : (r ^ 6) ^ n ≤ (r ^ 7) ^ n :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hr.le (by decide)) _
  calc
    _ ≤ _ := prior n (by omega)
    _ = (B * r ^ 6) * (r ^ 6) ^ n * Y ^ 2 := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity))
      (pow_le_pow_left₀ hY hyw 2) (sq_nonneg _) (by positivity)

#print axioms geomCost_pos
#print axioms geometric_step
#print axioms bootstrap_step
#print axioms bootstrap_four
#print axioms seed_growth

end Dyadic

section Assembly

/-- Lower endpoint penalty at source lines 209–212. -/
def penalty (σ κ k₀ δ : ℝ) : ℝ := Real.exp (σ * (κ - k₀)) * δ

theorem penalty_pos {σ κ k₀ δ : ℝ} (hδ : 0 < δ) : 0 < penalty σ κ k₀ δ :=
  mul_pos (Real.exp_pos _) hδ

theorem penalty_fixed (σ k₀ δ : ℝ) : penalty σ k₀ k₀ δ = δ := by
  simp [penalty]

/-- The annulus estimate (lines 1360–1365), stated pointwise to cover
the possibility of an empty set of indices. -/
structure Annular (s c H Q D Y : ℝ) (F : ℕ → ℝ) : Prop where
  low : Y ≤ H * (D + Q ^ (-(s + 1/2)))
  shell : ∀ j : ℕ, (2:ℝ) ^ j ≤ c * Q →
    Real.sqrt 2 ^ j * F j ≤ H * (D + Q ^ (-(s + 1/2)))

/-- Remaining Fourier estimates, before scalar summation and optimization.
The index n counts shells and can be zero. The last term of supSplit is
R^(-b/2) with R = t². L and Z denote the L² and L∞ errors. -/
structure FourierSplit (b : ℕ) (s c H Q Y L Z : ℝ) (F : ℕ → ℝ) : Prop where
  y_nonneg : 0 ≤ Y
  f_nonneg : ∀ j, 0 ≤ F j
  l2Split : ∃ n : ℕ, (∀ j < n, (2:ℝ)^j ≤ c*Q) ∧
    L ^ 2 ≤ H ^ 2 * (Y ^ 2 + (∑ j ∈ range n, F j ^ 2) + (Q ^ (-s)) ^ 2)
  supSplit : ∀ t : ℝ, 1 ≤ t → t ≤ Real.sqrt (c*Q/2) →
    ∃ n : ℕ, (∀ j < n, (2:ℝ)^j ≤ 2*t^2) ∧
      Z ≤ H * (Y + (∑ j ∈ range n, (2:ℝ)^j * F j) + (1/t)^b)

/-- Conditions entering the last step of the proof. These are estimates
for the Fourier pieces, not the claimed final stability rates. -/
structure Recovery (b : ℕ) (s c H Q D L Z : ℝ) : Prop where
  hc : 0 < c
  hc1 : c ≤ 1
  hH : 1 ≤ H
  hQ : 0 < Q
  hD : 0 < D
  priorL : L ≤ H
  priorZ : Z ≤ H
  bands : 1 ≤ Q → ∃ Y : ℝ, ∃ F : ℕ → ℝ,
    Annular s c H Q D Y F ∧ FourierSplit b s c H Q Y L Z F

def rateCost (c H : ℝ) (b : ℕ) : ℝ :=
  7 * H ^ 2 * (3 + (1 / Real.sqrt (c/2)) ^ b)

theorem cost_lower (c : ℝ) {H : ℝ} (hH : 1 ≤ H) (b : ℕ) :
    H ≤ 2 * H ^ 2 ∧ 2 * H ^ 2 ≤ rateCost c H b := by
  have hp : 0 ≤ (1 / Real.sqrt (c/2)) ^ b := by positivity
  unfold rateCost
  constructor
  · nlinarith [sq_nonneg (H-1)]
  · nlinarith only [sq_nonneg H, mul_nonneg (sq_nonneg H) hp]

theorem cost_pos (c : ℝ) {H : ℝ} (hH : 1 ≤ H) (b : ℕ) :
    0 < rateCost c H b := by
  obtain ⟨h, h'⟩ := cost_lower c hH b
  exact zero_lt_one.trans_le (hH.trans (h.trans h'))

/-- Sum the squared Fourier shell bounds with no dependence on n. -/
theorem l2_sum {F : ℕ → ℝ} {n : ℕ} {V : ℝ} (hF : ∀ j, 0 ≤ F j)
    (hs : ∀ j < n, Real.sqrt 2 ^ j * F j ≤ V) :
    ∑ j ∈ range n, F j ^ 2 ≤ 2 * V ^ 2 := by
  have hb (j : ℕ) (hj : j < n) : F j ^ 2 ≤ V ^ 2 * (1/2:ℝ) ^ j := by
    have hp : 0 ≤ Real.sqrt 2 ^ j * F j := mul_nonneg (by positivity) (hF j)
    have h := pow_le_pow_left₀ hp (hs j hj) 2
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
    exact h
  simpa using (Helmholtz2D.Annuli.shells F 0 n (V^2) (sq_nonneg _)
    (fun i hi => by simpa using hb i hi))

/-- Sum the Bernstein weights 2^j using √2^j F_j ≤ V. The displayed
constant 6 also covers an empty collection of shells. -/
theorem linfty_sum {F : ℕ → ℝ} {n : ℕ} {V t : ℝ} (hv : 0 ≤ V) (ht : 1 ≤ t)
    (window : ∀ j < n, (2:ℝ) ^ j ≤ 2 * t ^ 2)
    (hs : ∀ j < n, Real.sqrt 2 ^ j * F j ≤ V) :
    ∑ j ∈ range n, (2:ℝ)^j * F j ≤ 6 * t * V := by
  have ht0 := zero_lt_one.trans_le ht
  have hsqrt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hlarge : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hbound : Real.sqrt 2 ^ n ≤ 2*t := by
    cases n with
    | zero => rw [pow_zero]; linarith
    | succ m =>
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [← pow_mul, Nat.mul_comm (m+1) 2, pow_mul, hsqrt, pow_succ]
      nlinarith only [window m (Nat.lt_succ_self m)]
  have hg : (∑ j ∈ range n, Real.sqrt 2 ^ j) ≤ 6*t := by
    refine (Helmholtz2D.Annuli.geometric_growth hlarge n).trans ?_
    rw [div_le_iff₀ (sub_pos.mpr hlarge)]
    have hfrac : 4/3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith only [hbound, mul_le_mul_of_nonneg_right hfrac ht0.le]
  calc
    _ ≤ ∑ j ∈ range n, Real.sqrt 2 ^ j * V := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have heq : (2:ℝ) ^ j = (Real.sqrt 2 ^ j) ^ 2 := by
        rw [← pow_mul, Nat.mul_comm j 2, pow_mul, hsqrt]
      rw [heq, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs j (mem_range.mp hj)) (by positivity)
    _ = (∑ j ∈ range n, Real.sqrt 2 ^ j) * V := by rw [Finset.sum_mul]
    _ ≤ 6 * t * V := mul_le_mul_of_nonneg_right hg hv

/-- Direct L² assembly for Q ≥ 1 (line 1412). -/
theorem l2_assembly {b : ℕ} {s c H Q D Y L Z : ℝ} {F : ℕ → ℝ}
    (hH : 1 ≤ H) (hQ : 1 ≤ Q) (hD : 0 < D)
    (ann : Annular s c H Q D Y F) (split : FourierSplit b s c H Q Y L Z F) :
    L ≤ 2 * H ^ 2 * (D + Q ^ (-s)) := by
  have hH' := zero_lt_one.trans_le hH
  have hQ' := zero_lt_one.trans_le hQ
  let U := D + Q ^ (-s)
  have hU : 0 ≤ U := by unfold U; positivity
  have htail : Q ^ (-s) ≤ H * U :=
    (le_add_of_nonneg_left hD.le).trans (le_mul_of_one_le_left hU hH)
  have hrate : H * (D + Q ^ (-(s + 1/2))) ≤ H * U := by
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hQ (by linarith))) hH'.le
  obtain ⟨n, hn, hL⟩ := split.l2Split
  have hf := l2_sum (n := n) split.f_nonneg
    (fun j hj => (ann.shell j (hn j hj)).trans hrate)
  have hy := pow_le_pow_left₀ split.y_nonneg (ann.low.trans hrate) 2
  have ht := pow_le_pow_left₀ (Real.rpow_nonneg hQ'.le (-s)) htail 2
  have hsum : Y ^ 2 + (∑ j ∈ range n, F j ^ 2) + (Q ^ (-s)) ^ 2 ≤
      4 * (H * U) ^ 2 := by linarith only [hf, hy, ht]
  have hs : L ^ 2 ≤ (2 * H ^ 2 * U) ^ 2 := by
    refine hL.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg H)).trans_eq ?_)
    ring
  exact (le_abs_self L).trans ((sq_le_sq₀ (abs_nonneg L)
    (show 0 ≤ 2 * H ^ 2 * U by positivity)).mp (by rwa [sq_abs]))

#print axioms penalty_pos
#print axioms penalty_fixed
#print axioms cost_lower
#print axioms cost_pos
#print axioms l2_sum
#print axioms linfty_sum
#print axioms l2_assembly

/-- The extra low-frequency error in the cutoff optimization is uniformly
controlled by the desired tail, since b/2 ≤ s. -/
theorem tail_uniform {s c Q t : ℝ} {b : ℕ} (hQ : 1 ≤ Q) (hc : c ≤ 1)
    (hs : (b:ℝ)/2 ≤ s) (ht : t ≤ Real.sqrt (c*Q/2)) :
    t * Q ^ (-(s + 1/2)) ≤ Q ^ (-((b:ℝ)/2)) := by
  have hQ' := zero_lt_one.trans_le hQ
  have hcut : c*Q/2 ≤ Q := by
    linarith only [hQ', mul_le_mul_of_nonneg_right hc hQ'.le]
  calc
    _ ≤ Real.sqrt Q * Q ^ (-(s + 1/2)) := mul_le_mul_of_nonneg_right
      (ht.trans (Real.sqrt_le_sqrt hcut)) (by positivity)
    _ = Q ^ (-s) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hQ']
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

theorem cutoff_power {c Q : ℝ} (hc : 0 < c) (hQ : 0 < Q) (b : ℕ) :
    (1 / Real.sqrt (c*Q/2)) ^ b =
      (1 / Real.sqrt (c/2)) ^ b * Q ^ (-((b:ℝ)/2)) := by
  have he : (1 / Real.sqrt Q) ^ b = Q ^ (-((b:ℝ)/2)) := by
    rw [one_div, Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_mul_natCast hQ.le,
      Real.rpow_neg hQ.le]
    have he' : (1:ℝ)/2 * (b:ℝ) = (b:ℝ)/2 := by ring
    rw [he']
  rw [show c*Q/2 = c/2*Q by ring, Real.sqrt_mul (show 0 ≤ c/2 by positivity),
    ← he, one_div, one_div, one_div, mul_inv, mul_pow]

/-- Fourier inversion after summing the low shells and before choosing
the optimal radius (lines 1414–1426). -/
theorem linfty_prebalance {b : ℕ} {s c H Q D Y L Z : ℝ} {F : ℕ → ℝ}
    (hH : 1 ≤ H) (hQ : 1 ≤ Q) (hD : 0 < D) (hc : 0 < c) (hc1 : c ≤ 1)
    (hs : (b:ℝ)/2 ≤ s)
    (ann : Annular s c H Q D Y F) (split : FourierSplit b s c H Q Y L Z F)
    (t : ℝ) (ht : 1 ≤ t) (ht' : t ≤ Real.sqrt (c*Q/2)) :
    Z ≤ 7 * H ^ 2 * (t * D + (1/t)^b + Q ^ (-((b:ℝ)/2))) := by
  have hQ' := zero_lt_one.trans_le hQ
  have hH' := zero_lt_one.trans_le hH
  have ht0 := zero_lt_one.trans_le ht
  let V := H * (D + Q ^ (-(s + 1/2)))
  have hv : 0 ≤ V := by unfold V; positivity
  have ht2 := (Real.le_sqrt ht0.le (show 0 ≤ c*Q/2 by positivity)).mp ht'
  obtain ⟨n, hn, hz⟩ := split.supSplit t ht ht'
  have hshell (j : ℕ) (hj : j < n) : Real.sqrt 2 ^ j * F j ≤ V :=
    ann.shell j ((hn j hj).trans (by linarith only [ht2]))
  have hsum := linfty_sum hv ht hn hshell
  have hy : Y ≤ t * V := ann.low.trans (le_mul_of_one_le_left hv ht)
  have htail := tail_uniform hQ hc1 hs ht'
  have hb : (1/t)^b ≤ 7 * H * (1/t)^b :=
    le_mul_of_one_le_left (by positivity) (by linarith only [hH])
  calc
    _ ≤ _ := hz
    _ ≤ H * (t*V + 6*t*V + 7*H*(1/t)^b) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hy hsum) hb) hH'.le
    _ = 7 * H ^ 2 * (t * D + (1/t)^b + t * Q ^ (-(s + 1/2))) := by unfold V; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl htail) (by positivity)

/-- Conditional conclusion of Theorem 1.1 with all scalar constants explicit.
Here b = 2a is the integer power obtained after setting t = √R. -/
theorem stability {b : ℕ} {s c H Q D L Z : ℝ} (h : Recovery b s c H Q D L Z)
    (hs : (b:ℝ)/2 ≤ s) :
    L ≤ rateCost c H b * (D + Q ^ (-s)) ∧
    Z ≤ rateCost c H b * (D ^ ((b:ℝ) / ((b:ℝ)+1)) + Q ^ (-((b:ℝ)/2))) := by
  obtain ⟨hcost, hbig⟩ := cost_lower c h.hH b
  have hc := h.hc
  have hQ := h.hQ
  have hD := h.hD
  have hH := h.hH
  have hH' := zero_lt_one.trans_le hH
  have hpos := cost_pos c hH b
  by_cases hlarge : 1 ≤ Q
  · obtain ⟨Y, F, ann, split⟩ := h.bands hlarge
    constructor
    · exact (l2_assembly hH hlarge hD ann split).trans
        (mul_le_mul_of_nonneg_right hbig (by positivity))
    · have hz : Z ≤ 7 * H ^ 2 := h.priorZ.trans (hcost.trans (by nlinarith [sq_nonneg H]))
      have hopt := Helmholtz2D.Balance.data_rate b hD (by positivity)
        (show 0 < Real.sqrt (c*Q/2) by positivity)
        (show 0 ≤ Q ^ (-((b:ℝ)/2)) by positivity) hz
        (linfty_prebalance hH hlarge hD hc h.hc1 hs ann split)
      rw [cutoff_power hc hQ b] at hopt
      refine hopt.trans ?_
      unfold rateCost
      rw [mul_assoc (7 * H ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : 0 ≤ D ^ ((b:ℝ) / ((b:ℝ)+1)) := by positivity
      have h2 : 0 ≤ Q ^ (-((b:ℝ)/2)) := by positivity
      have h3 : 0 ≤ (1 / Real.sqrt (c/2)) ^ b := by positivity
      nlinarith only [h1, h2, mul_nonneg h3 h1]
  · have hsmall := le_of_not_ge hlarge
    have hs0 : 0 ≤ s := (by positivity : (0:ℝ) ≤ (b:ℝ)/2).trans hs
    have h2 : 1 ≤ Q ^ (-s) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hQ hsmall (neg_nonpos.mpr hs0)
    have hinf : 1 ≤ Q ^ (-((b:ℝ)/2)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hQ hsmall (neg_nonpos.mpr (by positivity))
    constructor
    · exact h.priorL.trans ((hcost.trans hbig).trans
        (le_mul_of_one_le_right hpos.le (h2.trans (le_add_of_nonneg_left hD.le))))
    · exact h.priorZ.trans ((hcost.trans hbig).trans
        (le_mul_of_one_le_right hpos.le (hinf.trans (le_add_of_nonneg_left (by positivity)))))

theorem stability_c11 {c H Q D L Z : ℝ} (h : Recovery 4 2 c H Q D L Z) :
    L ≤ rateCost c H 4 * (D + Q ^ (-(2:ℝ))) ∧
    Z ≤ rateCost c H 4 * (D ^ (4/5:ℝ) + Q ^ (-(2:ℝ))) := by
  simpa only [Nat.cast_ofNat, show (4:ℝ)+1 = 5 by norm_num,
    show (4:ℝ)/2 = 2 by norm_num] using stability h (by norm_num)

theorem stability_h52 {c H Q D L Z : ℝ} (h : Recovery 3 (5/2) c H Q D L Z) :
    L ≤ rateCost c H 3 * (D + Q ^ (-(5/2:ℝ))) ∧
    Z ≤ rateCost c H 3 * (D ^ (3/4:ℝ) + Q ^ (-(3/2:ℝ))) := by
  simpa only [Nat.cast_ofNat, show (3:ℝ)+1 = 4 by norm_num] using stability h (by norm_num)

#print axioms tail_uniform
#print axioms cutoff_power
#print axioms linfty_prebalance
#print axioms stability
#print axioms stability_c11
#print axioms stability_h52

end Assembly

section AssembleBranches

/-- The dyadic fourth root supplies the bases used by bootstrap_four. -/
def rootFour : ℝ := Real.sqrt (Real.sqrt 2)

theorem rootFour_gt : 1 < rootFour := by
  have h : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  exact (Real.lt_sqrt zero_le_one).mpr (by simpa using h)

theorem rootFour_sq : rootFour ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem rootFour_four : rootFour ^ 4 = 2 := by
  rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, rootFour_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- The H^{-1/2} shell contribution gains another 2^{-J/2} compared
to the L² sum. Includes n = 0 (line 1395). -/
theorem negative_tail {F : ℕ → ℝ} {G W : ℝ} (J n : ℕ)
    (hG : 0 ≤ G) (hW : 0 ≤ W)
    (hf : ∀ i < n, F (J+i) ^ 2 ≤ G * (1/2:ℝ) ^ (J+i) * W ^ 2) :
    Real.sqrt (∑ i ∈ range n, (1/2:ℝ) ^ (J+i) * F (J+i) ^ 2) ≤
      Real.sqrt (2*G) * (1/2:ℝ) ^ J * W := by
  have hl (i : ℕ) (hi : i < n) :
      F (J+i) ^ 2 ≤ G * W ^ 2 * (1/2:ℝ) ^ (J+i) :=
    (hf i hi).trans_eq (by ring)
  have hs := Helmholtz2D.Annuli.shells F J n (G * W ^ 2) (by positivity) hl
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ i ∈ range n, (1/2:ℝ) ^ J * F (J+i) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
        (sq_nonneg _)
    _ = (1/2:ℝ) ^ J * ∑ i ∈ range n, F (J+i) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (1/2:ℝ) ^ J * (2 * (G * W ^ 2) * (1/2:ℝ) ^ J) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [mul_pow (Real.sqrt (2*G) * _), mul_pow (Real.sqrt (2*G)),
        Real.sq_sqrt (by positivity : 0 ≤ 2*G)]
      ring

/-- Tail conversion for K ≤ Q < βK at lines 1410–1411. -/
theorem convert_tail {K Q β p : ℝ} (hk : 0 < K) (hq : 0 < Q)
    (hb : 0 < β) (hp : 0 ≤ p) (hcap : Q ≤ β*K) :
    K ^ (-p) ≤ β ^ p * Q ^ (-p) := by
  rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow,
    ← Real.mul_rpow hb.le (inv_nonneg.mpr hq.le)]
  apply Real.rpow_le_rpow (by positivity) _ hp
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hk hq, one_mul]
  exact hcap

/-- Constant for the squared F_j estimate after four passes, before
absorbing the low-frequency terms. In particular, A and B here must be
independent of Λ. -/
def shellCost (A B : ℝ) (d : ℕ) : ℝ :=
  A * (1 + finalCost rootFour A (B * rootFour ^ 6) d)

def leakage (A B C : ℝ) (d J : ℕ) : ℝ :=
  C * Real.sqrt (2 * shellCost A B d) * (1/2:ℝ)^J

/-- Inputs from the real-frequency argument, lines 1370–1410.
A, B and C are independent of the large starting frequency. Only Λ₀,
which multiplies D, may depend on the choice of J through Λ.
The hypothesis on u + leakage is the quantitative absorption threshold. -/
structure DirectInput (s c H K β Q D Y : ℝ) (F : ℕ → ℝ) where
  X : ℕ → ℝ
  J : ℕ
  d : ℕ
  N : ℕ
  n : ℕ
  A : ℝ
  B : ℝ
  C : ℝ
  Λ₀ : ℝ
  u : ℝ
  T : ℝ
  T₀ : ℝ
  hA : 0 ≤ A
  hB : 0 ≤ B
  hC : 0 ≤ C
  hΛ : 0 ≤ Λ₀
  hu : 0 ≤ u
  hT₀ : 0 ≤ T₀
  radius : ∀ j : ℕ, (2:ℝ)^j ≤ c*Q → j + 5*d ≤ N
  covered : ∀ i < n, J+i + 5*d ≤ N
  start : ∀ j < J, Real.sqrt 2 ^ j * F j ≤ Real.sqrt A * (Λ₀ * D + Y)
  measurements : RealMeasurements K D Y A Λ₀ J d N X F
  split : ∀ k, k ≤ N → X k ^ 2 ≤ A * (Λ₀ * D + Y) ^ 2 +
    A * ∑ j ∈ range (k+1), (Real.sqrt 2) ^ j * F j ^ 2
  prior : ∀ k, k ≤ N → X k ^ 2 ≤ B * (rootFour ^ 6) ^ (k+1) * Y ^ 2
  negative : Y ≤ Λ₀ * D + u * Y +
    C * Real.sqrt (∑ i ∈ range n, (1/2:ℝ) ^ (J+i) * F (J+i) ^ 2) + T
  tail : T ≤ T₀ * K ^ (-(s + 1/2))
  small : u + leakage A B C d J ≤ 1/2
  budget : (1 + Real.sqrt (shellCost A B d)) *
    (4 * Λ₀ + 2 * (T₀ * β ^ (s + 1/2))) ≤ H

/-- Low shells use the small-ball bound. High shells use Proposition 4.1.
In particular there is no validity issue when 2^J is already above the
last shell. -/
theorem direct_shells {s c H K β Q D Y : ℝ} {F : ℕ → ℝ}
    (h : DirectInput s c H K β Q D Y F) (hd : 0 ≤ D) (hy : 0 ≤ Y)
    (hf : ∀ j, 0 ≤ F j) :
    0 ≤ shellCost h.A h.B h.d ∧
      ∀ j, j + 5*h.d ≤ h.N → F j ^ 2 ≤ shellCost h.A h.B h.d *
        (1/2:ℝ) ^ j * (h.Λ₀ * D + Y) ^ 2 := by
  have hA := h.hA
  have hB := h.hB
  have hΛ := h.hΛ
  have hr := rootFour_gt
  let W := h.Λ₀ * D + Y
  have hW : 0 ≤ W := by unfold W; positivity
  have data : ShellData rootFour h.A W h.d h.N h.X F := by
    constructor
    · intro k hk
      rw [rootFour_sq]
      exact h.split k hk
    · intro j hj
      rw [rootFour_four, ← one_div]
      by_cases hlow : j < h.J
      · have hnon : 0 ≤ Real.sqrt 2 ^ j * F j := mul_nonneg (by positivity) (hf j)
        have hp := pow_le_pow_left₀ hnon (h.start j hlow) 2
        rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul,
          Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_pow, Real.sq_sqrt hA] at hp
        have hp' : F j ^ 2 ≤ h.A * W ^ 2 * (1/2:ℝ)^j := by
          rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity),
            mul_comm (F j ^ 2)]
          exact hp
        calc
          _ ≤ _ := hp'
          _ = h.A * (1/2:ℝ)^j * W ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
            (by positivity)
      · exact high_shell h.measurements hf j (le_of_not_gt hlow) hj
  have seed := seed_growth hr hB hy (le_add_of_nonneg_left (mul_nonneg hΛ hd)) h.prior
  obtain ⟨hfin, _, out⟩ := bootstrap_four hr hA (by positivity) data seed
  constructor
  · unfold shellCost
    exact mul_nonneg hA (add_nonneg zero_le_one hfin)
  · intro j hj
    have hfinal := out j hj
    rw [rootFour_four, ← one_div] at hfinal
    exact hfinal

/-- Carry the bootstrap into the small feedback estimate for Y. All Λ
dependence in the final bound now occurs in the coefficient of D. -/
theorem direct_annular {s c H K β Q D Y : ℝ} {F : ℕ → ℝ}
    (h : DirectInput s c H K β Q D Y F) (hd : 0 ≤ D) (hy : 0 ≤ Y)
    (hf : ∀ j, 0 ≤ F j) (hk : 0 < K) (hq : 0 < Q) (hb : 0 < β)
    (hcap : Q < β*K) (hs : 0 ≤ s + 1/2) :
    Annular s c H Q D Y F := by
  let W := h.Λ₀ * D + Y
  let G := shellCost h.A h.B h.d
  let T' := h.T₀ * β ^ (s + 1/2)
  let E := D + Q ^ (-(s + 1/2))
  have hΛ := h.hΛ
  have hC := h.hC
  have ht₀ := h.hT₀
  have hW : 0 ≤ W := by unfold W; positivity
  have ht' : 0 ≤ T' := by unfold T'; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨hg, hshell⟩ := direct_shells h hd hy hf
  have hG : 0 ≤ G := hg
  have hneg := negative_tail h.J h.n hG hW
    (fun i hi => hshell (h.J+i) (h.covered i hi))
  have hineq : Y ≤ h.Λ₀ * D + h.u * Y +
      leakage h.A h.B h.C h.d h.J * (h.Λ₀ * D + Y) + h.T := by
    refine h.negative.trans ?_
    exact add_le_add (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left hneg hC).trans_eq (by unfold leakage G W; ring))) le_rfl
  have hY := Helmholtz2D.Annuli.absorb hy hΛ hd h.hu h.small hineq
  have ht : h.T ≤ T' * Q ^ (-(s + 1/2)) := by
    refine h.tail.trans ((mul_le_mul_of_nonneg_left (convert_tail hk hq hb hs hcap.le)
      ht₀).trans_eq ?_)
    unfold T'
    ring
  have hw : W ≤ (4 * h.Λ₀ + 2 * T') * E := by
    unfold W E
    nlinarith only [hY, ht, mul_nonneg ht' hd,
      mul_nonneg hΛ (Real.rpow_nonneg hq.le (-(s + 1/2)))]
  have hcost : (1 + Real.sqrt G) * W ≤ H * E := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 1 + Real.sqrt G)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.budget hE
  constructor
  · exact (show Y ≤ W from le_add_of_nonneg_left (mul_nonneg hΛ hd)).trans
      ((le_mul_of_one_le_left hW (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans hcost)
  · intro j hj
    have hsq := hshell j (h.radius j hj)
    have hp : Real.sqrt 2 ^ j * F j ≤ Real.sqrt G * W := by
      apply (sq_le_sq₀ (mul_nonneg (by positivity) (hf j)) (by positivity)).mp
      rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_pow, Real.sq_sqrt hG]
      refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (2:ℝ)^j)).trans_eq ?_
      change (2:ℝ)^j * (G * (1/2:ℝ)^j * W^2) = G * W^2
      rw [div_pow, one_pow]
      field_simp <;> ring
    exact hp.trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hW).trans hcost)

#print axioms rootFour_gt
#print axioms rootFour_sq
#print axioms rootFour_four
#print axioms negative_tail
#print axioms convert_tail
#print axioms direct_shells
#print axioms direct_annular

/-- Exponential smallness from Corollary 3.1 dominates the necessary
negative-Sobolev tail. The same bound covers p = 5/2 and p = 3. -/
theorem exponential_tail {d Q p : ℝ} (hd : 0 < d) (hQ : 1 ≤ Q) (hp : p ≤ 3) :
    Real.exp (-(d * Q)) ≤ (3/d) ^ 3 * Q ^ (-p) := by
  have hq := zero_lt_one.trans_le hQ
  have hx : 0 < d * Q / 3 := by positivity
  have hcube : (d*Q/3) ^ 3 ≤ Real.exp (d*Q) := by
    have hm : d*Q/3 ≤ Real.exp (d*Q/3) := by
      linarith only [Real.add_one_le_exp (d*Q/3)]
    have he : Real.exp (d*Q/3) ^ 3 = Real.exp (d*Q) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      <;> ring
    exact (pow_le_pow_left₀ hx.le hm 3).trans_eq he
  calc
    _ = (Real.exp (d * Q))⁻¹ := Real.exp_neg _
    _ ≤ ((d*Q/3)^3)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hcube
    _ = (3/d)^3 * Q ^ (-(3:ℝ)) := by
      rw [Real.rpow_neg hq.le, show Q ^ (3:ℝ) = Q ^ (3:ℕ) by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast Q 3]
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ (by linarith only [hp])) (by positivity)

/-- Large-radius branch. X is the half-derivative norm on the ball of
radius 2cQ, as in Corollary 3.1. -/
structure LargeInput (s c H Q Y : ℝ) (F : ℕ → ℝ) where
  X : ℝ
  A : ℝ
  d : ℝ
  T : ℝ
  hA : 0 ≤ A
  hd : 0 < d
  hT : 0 ≤ T
  small : X ≤ A * Real.exp (-(d * Q))
  ball : ∀ j : ℕ, (2:ℝ)^j ≤ c * Q → Real.sqrt 2 ^ j * F j ≤ X
  low : Y ≤ X + T * Q ^ (-(s + 1/2))
  budget : A * (3/d)^3 + T ≤ H

theorem large_annular {s c H Q D Y : ℝ} {F : ℕ → ℝ}
    (h : LargeInput s c H Q Y F) (hd : 0 ≤ D) (hQ : 1 ≤ Q)
    (hH : 0 ≤ H) (hs : s + 1/2 ≤ 3) :
    Annular s c H Q D Y F := by
  have hq := zero_lt_one.trans_le hQ
  have hx := h.small.trans
    (mul_le_mul_of_nonneg_left (exponential_tail h.hd hQ hs) h.hA)
  have hb : h.X + h.T * Q ^ (-(s + 1/2)) ≤ H * (D + Q ^ (-(s + 1/2))) := by
    calc
      _ ≤ (h.A * (3/h.d)^3 + h.T) * Q ^ (-(s + 1/2)) := by
        rw [add_mul, mul_assoc h.A]
        exact add_le_add hx le_rfl
      _ ≤ H * Q ^ (-(s + 1/2)) :=
        mul_le_mul_of_nonneg_right h.budget (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) hH
  exact ⟨h.low.trans hb, fun j hj => (h.ball j hj).trans
    ((le_add_of_nonneg_right (mul_nonneg h.hT (by positivity))).trans hb)⟩

/-- Joint hypotheses *before* summing and absorbing the real-band
recurrence or applying the large-radius estimate. The constants H and c
are fixed across the branches. -/
structure RecoverySources (b : ℕ) (s c H K β Q D L Z : ℝ) : Prop where
  hc : 0 < c
  hc1 : c ≤ 1
  hH : 1 ≤ H
  hK : 0 < K
  hβ : 1 < β
  hQ : K ≤ Q
  hD : 0 < D
  priorL : L ≤ H
  priorZ : Z ≤ H
  inputs : 1 ≤ Q → ∃ Y : ℝ, ∃ F : ℕ → ℝ,
    FourierSplit b s c H Q Y L Z F ∧
    (β*K ≤ Q → Nonempty (LargeInput s c H Q Y F)) ∧
    (Q < β*K → Nonempty (DirectInput s c H K β Q D Y F))

theorem build_recovery {b : ℕ} {s c H K β Q D L Z : ℝ}
    (h : RecoverySources b s c H K β Q D L Z)
    (hs : 0 ≤ s + 1/2) (hs' : s + 1/2 ≤ 3) :
    Recovery b s c H Q D L Z := by
  have hq := h.hK.trans_le h.hQ
  refine ⟨h.hc, h.hc1, h.hH, hq, h.hD, h.priorL, h.priorZ, ?_⟩
  intro hQ
  obtain ⟨Y, F, split, large, direct⟩ := h.inputs hQ
  refine ⟨Y, F, ?_, split⟩
  by_cases hlarge : β*K ≤ Q
  · obtain ⟨hl⟩ := large hlarge
    exact large_annular hl h.hD.le hQ (zero_le_one.trans h.hH) hs'
  · have hsmall := lt_of_not_ge hlarge
    obtain ⟨hr⟩ := direct hsmall
    exact direct_annular hr h.hD.le split.y_nonneg split.f_nonneg
      h.hK hq (zero_lt_one.trans h.hβ) hsmall hs

/-- Theorem 1.1, C^{1,1} branch, conditional on the pre-summation inputs. -/
theorem from_sources_c11 {c H K β Q D L Z : ℝ}
    (h : RecoverySources 4 2 c H K β Q D L Z) :
    L ≤ rateCost c H 4 * (D + Q ^ (-(2:ℝ))) ∧
    Z ≤ rateCost c H 4 * (D ^ (4/5:ℝ) + Q ^ (-(2:ℝ))) :=
  stability_c11 (build_recovery h (by norm_num) (by norm_num))

/-- Theorem 1.1, H^{5/2} branch, conditional on the pre-summation inputs. -/
theorem from_sources_h52 {c H K β Q D L Z : ℝ}
    (h : RecoverySources 3 (5/2) c H K β Q D L Z) :
    L ≤ rateCost c H 3 * (D + Q ^ (-(5/2:ℝ))) ∧
    Z ≤ rateCost c H 3 * (D ^ (3/4:ℝ) + Q ^ (-(3/2:ℝ))) :=
  stability_h52 (build_recovery h (by norm_num) (by norm_num))

#print axioms exponential_tail
#print axioms large_annular
#print axioms build_recovery
#print axioms from_sources_c11
#print axioms from_sources_h52

end AssembleBranches
end Helmholtz.Nontrapping
end
