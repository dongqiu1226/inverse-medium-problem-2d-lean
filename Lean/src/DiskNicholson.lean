import DiskBessel

/-!
# A single cutoff for interior Bessel modes and exterior Hankel factors

Class C, Lemma 5.1 applied on the disk of Lemma 5.8. Use the positive
Nicholson kernel at x = kR directly. For n ≤ 3x/4 the comparison uses
the order-zero kernel at x/4. Above 3x/4, keep half the exponential
and optimize the other half against the growing angular mode.
No order recurrence or large-order asymptotic is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Radial

def exponentCost (x : ℝ) (q : ℝ × ℝ) := 2*x*Real.sinh q.1*Real.cosh q.2

theorem cost_linear {x : ℝ} (hx : 0 < x) {q : ℝ × ℝ} (hq : q ∈ quadrant) :
    2*x*q.1 ≤ exponentCost x q := by
  have ht : 0 < q.1 := hq.1
  have hs : q.1 ≤ Real.sinh q.1 := ZeroOrder.sinh_lower ht.le
  calc
    _ ≤ 2*x*Real.sinh q.1 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (by positivity) (ht.le.trans hs))
      (Real.one_le_cosh _)

theorem cost_exp {x : ℝ} (hx : 0 < x) {q : ℝ × ℝ} (hq : q ∈ quadrant) :
    x*Real.exp q.1 - x ≤ exponentCost x q := by
  have ht : 0 < q.1 := hq.1
  have hs : Real.exp (-q.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    _ ≤ 2*x*Real.sinh q.1 := by
      rw [Real.sinh_eq]
      nlinarith [mul_le_mul_of_nonneg_left hs hx.le]
    _ ≤ _ := le_mul_of_one_le_right
      (mul_nonneg (by positivity) (ht.le.trans (ZeroOrder.sinh_lower ht.le)))
      (Real.one_le_cosh _)

theorem weight_exp (n : ℕ) (x : ℝ) {q : ℝ × ℝ} (hq : q ∈ quadrant) :
    weight n x q ≤ Real.exp (2*(n:ℝ)*q.1 - exponentCost x q) := by
  have ht : 0 < q.1 := hq.1
  have hh (s : ℝ) (hs : 0 ≤ s) : Real.cosh s ≤ Real.exp s := by
    have h := Real.exp_le_exp.mpr (show -s ≤ s by linarith)
    rw [Real.cosh_eq]
    linarith
  rw [sub_eq_neg_add,Real.exp_add]
  unfold weight
  try push_cast
  exact mul_le_mul_of_nonneg_left (hh _ (by positivity)) (Real.exp_pos _).le

theorem order_zero_weight (x : ℝ) (q : ℝ × ℝ) :
    weight 0 x q = Real.exp (-exponentCost x q) := by
  simp [weight,exponentCost]

theorem interior_compare {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : (n:ℝ) ≤ 3*x/4)
    {q : ℝ × ℝ} (hq : q ∈ quadrant) :
    weight n x q ≤ weight 0 (x/4) q := by
  have ht : 0 < q.1 := hq.1
  have he : exponentCost (x/4) q = exponentCost x q / 4 := by
    unfold exponentCost
    ring
  rw [order_zero_weight,he]
  refine (weight_exp _ _ hq).trans (Real.exp_le_exp.mpr ?_)
  linarith [cost_linear hx hq,mul_le_mul_of_nonneg_right hn ht.le]

/-- The optimization is elementary even for real t. -/
theorem exponential_cost {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    Real.exp (n*t - x*Real.exp t/4) ≤ (4*(n:ℝ)/(Real.exp 1*x))^n := by
  let y := x*Real.exp t/(4*(n:ℝ))
  have hy : y ≤ Real.exp (y-1) := by linarith [Real.add_one_le_exp (y-1)]
  have hz : Real.exp 1 * y ≤ Real.exp y := by
    refine (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,show 1+(y-1) = y by ring]
  have hm : Real.exp (t-y) ≤ 4*(n:ℝ)/(Real.exp 1*x) := by
    rw [Real.exp_sub,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    unfold y at hz
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp at hz
    nlinarith
  rw [show (n:ℝ)*t - x*Real.exp t/4 = n*(t-y) by
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      unfold y
      field_simp
      <;> ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hm n

def orderCost (n : ℕ) (x : ℝ) := Real.exp (x/4) * (4*(n:ℝ)/(Real.exp 1*x))^n

theorem orderCost_nonneg (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ orderCost n x := by
  unfold orderCost
  positivity

theorem exterior_compare {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    {q : ℝ × ℝ} (hq : q ∈ quadrant) :
    weight n x q ≤ (orderCost n x)^2 * weight 0 (x/2) q := by
  have hh : exponentCost (x/2) q = exponentCost x q / 2 := by
    unfold exponentCost
    ring
  have he : 2*(n:ℝ)*q.1 - exponentCost x q ≤
      2*(x/4 + (n*q.1 - x*Real.exp q.1/4)) + -exponentCost (x/2) q := by
    rw [hh]
    linarith [cost_exp hx hq]
  rw [order_zero_weight]
  refine (weight_exp _ _ hq).trans ((Real.exp_le_exp.mpr he).trans ?_)
  rw [Real.exp_add,two_mul,Real.exp_add,← sq,Real.exp_add]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
  exact mul_le_mul_of_nonneg_left (exponential_cost hx hn q.1) (Real.exp_pos _).le

theorem compare_nicholson {H : Profile} (h : Nicholson H)
    {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c) {n : ℕ}
    (hw : ∀ q ∈ quadrant, weight n x q ≤ c^2 * weight 0 y q) :
    ‖H n x‖ ≤ c * (2 / Real.sqrt y) := by
  obtain ⟨hi,he⟩ := h n x hx
  obtain ⟨hi₀,he₀⟩ := h 0 y hy
  have hi' : (∫ q in quadrant, weight n x q) ≤
      ∫ q in quadrant, c^2 * weight 0 y q := by
    apply integral_mono_ae hi (hi₀.const_mul (c^2))
    filter_upwards [ae_restrict_mem (show MeasurableSet quadrant from
      measurableSet_Ioi.prod measurableSet_Ioi)] with q hq
    exact hw q hq
  rw [integral_const_mul] at hi'
  have hh : ‖H n x‖^2 ≤ (c * ‖H 0 y‖)^2 := by
    rw [he,mul_pow,he₀]
    exact (mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ 8 / π^2)).trans_eq (by ring)
  have hs := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (by positivity)] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (zero_decay h hy) hc)

theorem low_hankel {H : Profile} (h : Nicholson H) {x : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : (n:ℝ) ≤ 3*x/4) : ‖H n x‖ ≤ 4 / Real.sqrt x := by
  have hh := compare_nicholson h hx (show 0 < x/4 by positivity) zero_le_one
    (n := n) (fun _ hq => by simpa only [one_pow,one_mul] using interior_compare hx hn hq)
  rw [one_mul,Real.sqrt_div hx.le,show Real.sqrt 4 = 2 by norm_num] at hh
  exact hh.trans_eq (by ring)

theorem high_hankel {H : Profile} (h : Nicholson H) {x : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : 0 < n) :
    ‖H n x‖ ≤ orderCost n x * (2 / Real.sqrt (x/2)) :=
  compare_nicholson h hx (by positivity) (orderCost_nonneg n hx)
    (fun _ hq => exterior_compare hx hn hq)

theorem factorial_scale {n : ℕ} :
    (n:ℝ)^n / (n.factorial:ℝ) ≤ Real.exp 1 ^ n := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hs := positive_series n
  refine (hs.summable.le_tsum n (fun j _ => by positivity)).trans (hs.tsum_eq.le.trans ?_)
  rw [← Real.exp_nat_mul,mul_one]

theorem cost_times_first {x t : ℝ} (hx : 0 < x) (ht : |t| ≤ x/4) (n : ℕ) :
    orderCost n x * firstSize n t ≤ Real.exp (x/4) * (1/2:ℝ)^n := by
  have he : 4*(n:ℝ)/(Real.exp 1*x) * (|t|/2) ≤ (1/2) * (n:ℝ) / (Real.exp 1) := by
    calc
      _ ≤ 4*(n:ℝ)/(Real.exp 1*x) * ((x/4)/2) := by gcongr
      _ = _ := by field_simp <;> ring
  unfold orderCost firstSize
  rw [mul_assoc,← mul_div_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc
    _ ≤ ((1/2) * (n:ℝ) / (Real.exp 1))^n / (n.factorial:ℝ) := by gcongr
    _ = (1/2:ℝ)^n * ((n:ℝ)^n / (n.factorial:ℝ)) / (Real.exp 1)^n := by
      rw [div_pow,mul_pow]
      ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left factorial_scale (by positivity))

theorem ratio_upper {x t : ℝ} {n : ℕ} (ht : |t| ≤ x/4) (hn : 3*x/4 < (n:ℝ)) :
    x/4 + ratioSize n t ≤ (n:ℝ)*(3/8) := by
  have ht' : |t|/2 ≤ (n:ℝ)/6 := by linarith
  have he : ratioSize n t ≤ (n:ℝ)/36 := by
    rw [ratioSize,div_le_iff₀ (by positivity)]
    refine (pow_le_pow_left₀ (by positivity) ht' 2).trans ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem ratio_exp : Real.exp (3/8) ≤ 8/5 := by
  have h := Real.add_one_le_exp (-(3/8))
  rw [Real.exp_neg] at h
  have hh : 5/8 ≤ (Real.exp (3/8))⁻¹ := by linarith
  rw [← one_div,le_div_iff₀ (by positivity)] at hh
  linarith

theorem cost_bessel {x t : ℝ} (hx : 0 < x) (ht : |t| ≤ x/4)
    {n : ℕ} (hn : 3*x/4 < (n:ℝ)) :
    orderCost n x * (firstSize n t * Real.exp (ratioSize n t)) ≤ (4/5:ℝ)^n := by
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (cost_times_first hx ht n) (Real.exp_pos _).le).trans ?_
  rw [mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
  have he := Real.exp_le_exp.mpr (ratio_upper ht hn)
  rw [Real.exp_nat_mul] at he
  refine (mul_le_mul_of_nonneg_left (he.trans
    (pow_le_pow_left₀ (Real.exp_pos _).le ratio_exp n)) (by positivity)).trans_eq ?_
  rw [← mul_pow]
  norm_num

theorem sqrt_ratio {x : ℝ} (hx : 0 < x) :
    (2 / Real.sqrt (x/2)) / 4 ≤ (Real.sqrt x)⁻¹ := by
  have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  rw [Real.sqrt_div hx.le]
  calc
    _ = Real.sqrt 2 / 2 * (Real.sqrt x)⁻¹ := by rw [div_div_eq_mul_div]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by linarith)

theorem joint_decay {H : Profile} (h : Nicholson H) {x t : ℝ} (hx : 0 < x)
    (ht : |t| ≤ x/4) {n : ℕ} (hn : 3*x/4 < (n:ℝ)) :
    ‖H n x‖ / 4 * (firstSize n t * Real.exp (ratioSize n t)) ≤
      (Real.sqrt x)⁻¹ * (4/5:ℝ)^n := by
  have hn' : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by linarith)
  have hf : 0 ≤ firstSize n t := by unfold firstSize; positivity
  have hc := orderCost_nonneg n hx
  calc
    _ ≤ orderCost n x * (2 / Real.sqrt (x/2)) / 4 *
        (firstSize n t * Real.exp (ratioSize n t)) := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (high_hankel h hx hn') (by norm_num)) (by positivity)
    _ = (2 / Real.sqrt (x/2)) / 4 *
        (orderCost n x * (firstSize n t * Real.exp (ratioSize n t))) := by ring
    _ ≤ _ := mul_le_mul (sqrt_ratio hx) (cost_bessel hx ht hn) (by positivity) (by positivity)

def cutoffIndex (x : ℝ) := ⌊3*x/4⌋₊

def signedFactor (H : Profile) (x : ℝ) (i : ℤ) : ℂ :=
  (if i < 0 then (-1:ℂ)^i.natAbs else 1) * H i.natAbs x

theorem signed_norm (H : Profile) (x : ℝ) (i : ℤ) :
    ‖signedFactor H x i‖ = ‖H i.natAbs x‖ := by
  unfold signedFactor
  split <;> simp [norm_mul,norm_pow]

theorem low_cutoff {H : Profile} (h : Nicholson H) {k x : ℝ} (hk : 0 < k) (hx : k ≤ x)
    (i : ℤ) (hi : i.natAbs ≤ cutoffIndex x) : k * ‖signedFactor H x i‖^2 ≤ 16 := by
  have hp := hk.trans_le hx
  have hl : (i.natAbs:ℝ) ≤ 3*x/4 := (Nat.le_floor_iff (by positivity)).mp hi
  rw [signed_norm]
  calc
    _ ≤ x * (4 / Real.sqrt x)^2 :=
      mul_le_mul hx (pow_le_pow_left₀ (norm_nonneg _) (low_hankel h hp hl) 2)
        (sq_nonneg _) hp.le
    _ = _ := by rw [div_pow,Real.sq_sqrt hp.le]; field_simp <;> ring

theorem column_one {k : ℝ} (hk : 0 ≤ k) (n : ℤ) :
    ∀ᵐ x ∂μ, ‖radialColumns hk n x‖ ≤ 1 := by
  unfold radialColumns
  filter_upwards [grouped_representative hk n,
    Lp.coeFn_smul ((Complex.I^n)⁻¹) (grouped hk n)] with x hg hs
  rw [hs,Pi.smul_apply,norm_smul,norm_inv,norm_zpow,Complex.norm_I,one_zpow,inv_one,one_mul,hg]
  have hb := incident_bound k (point x) n
  rw [scalar_projection hk (radius x) n,norm_mul,Helmholtz.Simple.CircularData.periodC,
    Helmholtz.Simple.CircularData.periodR,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hb
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hb) (by positivity : 0 < 2*π)

theorem low_column {H : Profile} (h : Nicholson H) {k x : ℝ} (hk : 0 < k) (hx : k ≤ x)
    (i : ℤ) (hi : i.natAbs ≤ cutoffIndex x) :
    ∀ᵐ z ∂μ, ‖signedFactor H x i‖/4 * ‖radialColumns hk.le i z‖ ≤ (Real.sqrt x)⁻¹ := by
  have hp := hk.trans_le hx
  have hl : (i.natAbs:ℝ) ≤ 3*x/4 := (Nat.le_floor_iff (by positivity)).mp hi
  filter_upwards [column_one hk.le i] with z hz
  rw [signed_norm]
  refine (mul_le_of_le_one_right (by positivity) hz).trans ?_
  exact (div_le_div_of_nonneg_right (low_hankel h hp hl) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by ring)

theorem high_column {H : Profile} (h : Nicholson H) {k x : ℝ} (hk : 0 < k) (hx : k ≤ x)
    (i : ℤ) (hi : cutoffIndex x < i.natAbs) :
    ∀ᵐ z ∂μ, ‖signedFactor H x i‖/4 * ‖radialColumns hk.le i z‖ ≤
      (Real.sqrt x)⁻¹ * (4/5:ℝ)^i.natAbs := by
  have hp := hk.trans_le hx
  have hn : 3*x/4 < (i.natAbs:ℝ) :=
    lt_of_not_ge (fun hc => (not_le_of_gt hi) (Nat.le_floor hc))
  filter_upwards [column_bound hk.le i,domain_ae] with z hz hd
  have ht : |k*‖z‖| ≤ x/4 := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul hx (mem_domain.mp hd) (norm_nonneg _) hp.le).trans_eq (by ring)
  rw [signed_norm]
  exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans (joint_decay h hp ht hn)

#print axioms cost_linear
#print axioms cost_exp
#print axioms weight_exp
#print axioms order_zero_weight
#print axioms interior_compare
#print axioms exponential_cost
#print axioms orderCost_nonneg
#print axioms exterior_compare
#print axioms compare_nicholson
#print axioms low_hankel
#print axioms high_hankel
#print axioms factorial_scale
#print axioms cost_times_first
#print axioms ratio_upper
#print axioms ratio_exp
#print axioms cost_bessel
#print axioms sqrt_ratio
#print axioms joint_decay
#print axioms signed_norm
#print axioms low_cutoff
#print axioms column_one
#print axioms low_column
#print axioms high_column

end Helmholtz.Optimality.AngularParity.Disk
end
