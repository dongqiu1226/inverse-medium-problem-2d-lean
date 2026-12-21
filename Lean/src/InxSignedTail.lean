import InxTilt
import DiskNicholson

/-!
# A common propagating and rapidly decaying angular cutoff

Paper lines 1465–1472, Lemma 5.1. Class C. Here x = kb, y = k|z|,
q bounds |z|/b and q can approach one from below. In the positive
Nicholson integral use a different generating circle at each t. This
avoids deterioration of the tail estimate in the turning region.
The only unresolved scalar input in this file is Nicholson itself.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial

def buffer (q : ℝ) := (1+q)/2
def splitRatio (q : ℝ) := (1+buffer q)/2
def tiltSize (q : ℝ) := (buffer q-q)/(2*buffer q)
def saving (q : ℝ) := tiltSize q - tiltSize q * buffer q / splitRatio q
def geometric (q : ℝ) := Real.exp (-saving q)
def index (q x : ℝ) := ⌊splitRatio q * x⌋₊

section
variable {q : ℝ} (hq : 0 ≤ q) (h₁ : q < 1)

include hq in
theorem buffer_pos : 0 < buffer q := by unfold buffer; positivity

include h₁ in
theorem buffer_lt : buffer q < splitRatio q := by
  unfold splitRatio buffer
  linarith

include hq in
theorem split_pos : 0 < splitRatio q := by unfold splitRatio buffer; positivity

include h₁ in
theorem split_lt : splitRatio q < 1 := by unfold splitRatio buffer; linarith

include h₁ in
theorem split_gap : q < splitRatio q := by unfold splitRatio buffer; linarith

include hq h₁ in
theorem tilt_pos : 0 < tiltSize q :=
  div_pos (by unfold buffer; linarith) (mul_pos (by norm_num) (buffer_pos hq))

include hq h₁ in
theorem buffer_budget : q * Real.exp (tiltSize q) ≤ buffer q := by
  let d := tiltSize q
  have hp := buffer_pos hq
  have h : q ≤ buffer q * (1-d) := by
    have he : buffer q * d = (buffer q-q)/2 := by
      unfold d tiltSize
      field_simp <;> ring
    rw [mul_sub,mul_one,he]
    unfold buffer
    linarith
  have h' : 1-d ≤ Real.exp (-d) := by linarith [Real.add_one_le_exp (-d)]
  refine (mul_le_mul_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_left h' hp.le)) (Real.exp_pos d).le).trans_eq ?_
  change buffer q * Real.exp (-d) * Real.exp d = buffer q
  rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

include hq h₁ in
theorem saving_pos : 0 < saving q := by
  unfold saving
  rw [sub_pos,div_lt_iff₀ (split_pos hq)]
  exact mul_lt_mul_of_pos_left (buffer_lt h₁) (tilt_pos hq h₁)

theorem geometric_pos (p : ℝ) : 0 < geometric p := Real.exp_pos _

include hq h₁ in
theorem geometric_lt : geometric q < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (saving_pos hq h₁))

include hq h₁ in
theorem budget {n x : ℝ} (hn : splitRatio q * x ≤ n) :
    buffer q*x*tiltSize q ≤ n*(tiltSize q - saving q) := by
  have hp := split_pos hq
  have ht := tilt_pos hq h₁
  have hb := buffer_pos hq
  unfold saving
  rw [sub_sub_cancel,← mul_div_assoc,le_div_iff₀ hp]
  exact (le_of_eq (by ring :
    buffer q*x*tiltSize q*splitRatio q = splitRatio q*x*(tiltSize q*buffer q))).trans
    (mul_le_mul_of_nonneg_right hn (by positivity))

end

theorem shifted_sinh {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) :
    Real.sinh (t+d) ≤ Real.exp d * (Real.sinh t + d) := by
  have he : Real.sinh (t+d) = Real.exp d * Real.sinh t + Real.exp (-t) * Real.sinh d := by
    rw [Real.sinh_eq,Real.sinh_eq,Real.sinh_eq,show -(t+d) = -t + -d by ring,Real.exp_add,Real.exp_add]
    ring
  have hu : Real.sinh d ≤ Real.exp d * d := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*d)) (Real.exp_pos d).le
    rw [← Real.exp_add,show d + -2*d = -d by ring] at hh
    rw [Real.sinh_eq]
    linarith
  have hs := hd.trans (ZeroOrder.sinh_lower hd)
  rw [he,mul_add]
  exact add_le_add le_rfl ((mul_le_of_le_one_left hs
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans hu)

theorem shifted_argument {q x y t : ℝ} (hq : 0 ≤ q) (h₁ : q < 1)
    (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ q*x) (ht : 0 ≤ t) :
    y * Real.sinh (t+tiltSize q) ≤ buffer q*x*(Real.sinh t + tiltSize q) := by
  have hs := ht.trans (ZeroOrder.sinh_lower ht)
  have hd := tilt_pos hq h₁
  refine (mul_le_mul_of_nonneg_left (shifted_sinh ht hd.le) hy).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hs hd.le)
  calc
    _ ≤ q*x * Real.exp (tiltSize q) :=
      mul_le_mul_of_nonneg_right hyx (Real.exp_pos _).le
    _ = q*Real.exp (tiltSize q) * x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (buffer_budget hq h₁) hx.le

theorem interior_weight {q x : ℝ} (hq : 0 ≤ q) (hx : 0 < x) {n : ℕ}
    (hn : (n:ℝ) ≤ splitRatio q*x) {p : ℝ × ℝ} (hp : p ∈ quadrant) :
    weight n x p ≤ weight 0 ((1-splitRatio q)*x) p := by
  have ht : 0 < p.1 := hp.1
  have he : exponentCost ((1-splitRatio q)*x) p = (1-splitRatio q) * exponentCost x p := by
    unfold exponentCost
    ring
  rw [order_zero_weight,he]
  refine (weight_exp _ _ hp).trans (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_right hn ht.le,
    mul_le_mul_of_nonneg_left (cost_linear hx hp) (split_pos hq).le]

theorem exterior_exponent {q x y : ℝ} (hq : 0 ≤ q) (h₁ : q < 1)
    (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ q*x)
    {n : ℕ} (hn : splitRatio q*x ≤ (n:ℝ))
    {p : ℝ × ℝ} (hp : p ∈ quadrant) :
    2*(y * Real.sinh (p.1+tiltSize q) - (n:ℝ)*(p.1+tiltSize q)) +
      (2*(n:ℝ)*p.1 - exponentCost x p) ≤
    2*((n:ℝ) * (-saving q)) + -exponentCost ((1-splitRatio q)*x) p := by
  have ht : 0 < p.1 := hp.1
  have hs := ht.le.trans (ZeroOrder.sinh_lower ht.le)
  have ha : 2*x*Real.sinh p.1 ≤ exponentCost x p :=
    le_mul_of_one_le_right (mul_nonneg (by positivity) hs) (Real.one_le_cosh _)
  have he : exponentCost ((1-splitRatio q)*x) p = (1-splitRatio q)*exponentCost x p := by
    unfold exponentCost
    ring
  have hb : 2*x*Real.sinh p.1*buffer q ≤ exponentCost x p*splitRatio q :=
    mul_le_mul ha (buffer_lt h₁).le (buffer_pos hq).le
      ((mul_nonneg (by positivity) hs).trans ha)
  rw [he]
  linarith [shifted_argument hq h₁ hx hy hyx ht.le,budget hq h₁ hn]

theorem exterior_weight {q x y : ℝ} (hq : 0 ≤ q) (h₁ : q < 1)
    (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ q*x)
    {n : ℕ} (hn : splitRatio q*x ≤ (n:ℝ))
    {p : ℝ × ℝ} (hp : p ∈ quadrant) :
    ‖bessel n y‖^2 * weight n x p ≤
      (geometric q^n)^2 * weight 0 ((1-splitRatio q)*x) p := by
  have ht : 0 < p.1 := hp.1
  have hd := tilt_pos hq h₁
  have hw : 0 ≤ weight n x p := by
    unfold weight
    exact mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (Real.one_le_cosh _))
  have ht' := bessel_tilt hy (add_nonneg ht.le hd.le) n
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht' 2)
    (weight_exp n x hp) hw (sq_nonneg _)).trans ?_
  rw [order_zero_weight,geometric,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  exact exterior_exponent hq h₁ hx hy hyx hn hp

theorem low_norm {H : Profile} (h : Nicholson H) {q x : ℝ}
    (hq : 0 ≤ q) (h₁ : q < 1) (hx : 0 < x) {n : ℕ}
    (hn : (n:ℝ) ≤ splitRatio q*x) :
    ‖H n x‖ ≤ 2 / Real.sqrt ((1-splitRatio q)*x) := by
  have hp := mul_pos (sub_pos.mpr (split_lt h₁)) hx
  have hb := compare_nicholson h hx hp (show 0 ≤ (1:ℝ) by norm_num)
    (n := n) (fun p hq' => by simpa only [one_pow,one_mul] using interior_weight hq hx hn hq')
  simpa only [one_mul] using hb

theorem high_product {H : Profile} (h : Nicholson H) {q x y : ℝ}
    (hq : 0 ≤ q) (h₁ : q < 1) (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ q*x)
    {n : ℕ} (hn : splitRatio q*x ≤ (n:ℝ)) :
    ‖H n x‖ * ‖bessel n y‖ ≤ 2 / Real.sqrt ((1-splitRatio q)*x) * geometric q^n := by
  let u := (1-splitRatio q)*x
  have hu : 0 < u := mul_pos (sub_pos.mpr (split_lt h₁)) hx
  have hgeo := geometric_pos q
  obtain ⟨hi,he⟩ := h n x hx
  obtain ⟨hi₀,he₀⟩ := h 0 u hu
  have hh : (∫ p in quadrant, ‖bessel n y‖^2 * weight n x p) ≤
      ∫ p in quadrant, (geometric q^n)^2 * weight 0 u p := by
    apply integral_mono_ae (hi.const_mul _) (hi₀.const_mul _)
    filter_upwards [ae_restrict_mem (show MeasurableSet quadrant from
      measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    exact exterior_weight hq h₁ hx hy hyx hn hp
  rw [integral_const_mul,integral_const_mul] at hh
  have hs : (‖H n x‖ * ‖bessel n y‖)^2 ≤ (‖H 0 u‖ * geometric q^n)^2 := by
    rw [mul_pow,mul_pow,he,he₀]
    calc
      _ = (8/π^2) * (‖bessel n y‖^2 * ∫ p in quadrant, weight n x p) := by ring
      _ ≤ (8/π^2) * ((geometric q^n)^2 * ∫ p in quadrant, weight 0 u p) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  have hs' := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)] at hs'
  exact hs'.trans (mul_le_mul_of_nonneg_right (zero_decay h hu) (by positivity))

def lowConstant (q R : ℝ) := 4 / ((1-splitRatio q)*R)
def columnSize (q x : ℝ) := (2 / Real.sqrt ((1-splitRatio q)*x)) / 4

theorem column_nonneg (q x : ℝ) : 0 ≤ columnSize q x := by
  unfold columnSize
  positivity

theorem signed_low {H : Profile} (h : Nicholson H) {q k R : ℝ}
    (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (i : ℤ) (hi : i.natAbs ≤ index q (k*R)) :
    k * ‖signedFactor H (k*R) i‖^2 ≤ lowConstant q R := by
  have ha := split_pos hq
  have hb := sub_pos.mpr (split_lt h₁)
  have hi' : (i.natAbs:ℝ) ≤ splitRatio q*(k*R) := (Nat.le_floor_iff (by positivity)).mp hi
  rw [signed_norm]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (low_norm h hq h₁ (mul_pos hk hR) hi') 2) hk.le).trans_eq ?_
  unfold lowConstant
  rw [div_pow,Real.sq_sqrt (by positivity)]
  field_simp <;> ring

theorem signed_high {H : Profile} (h : Nicholson H) {q x y : ℝ}
    (hq : 0 ≤ q) (h₁ : q < 1) (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ q*x)
    (i : ℤ) (hi : index q x < i.natAbs) :
    ‖signedFactor H x i‖/4 * ‖bessel i.natAbs y‖ ≤ columnSize q x * geometric q^i.natAbs := by
  have hn : splitRatio q*x ≤ (i.natAbs:ℝ) :=
    le_of_not_gt (fun h' => (not_le_of_gt hi) (Nat.le_floor h'.le))
  rw [signed_norm,div_mul_eq_mul_div,columnSize,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (high_product h hq h₁ hx hy hyx hn) (by norm_num)

theorem scale_index {q k R : ℝ} (hq : 0 ≤ q) (hR : 0 < R) :
    k ≤ (splitRatio q * R)⁻¹ * ((index q (k*R) : ℝ) + 1) := by
  rw [inv_mul_eq_div,le_div_iff₀ (mul_pos (split_pos hq) hR)]
  have he := Nat.lt_floor_add_one (splitRatio q * (k*R))
  exact (le_of_eq (by ring : k * (splitRatio q * R) = splitRatio q * (k*R))).trans he.le

#print axioms buffer_pos
#print axioms buffer_lt
#print axioms split_pos
#print axioms split_lt
#print axioms split_gap
#print axioms tilt_pos
#print axioms buffer_budget
#print axioms saving_pos
#print axioms geometric_pos
#print axioms geometric_lt
#print axioms budget
#print axioms shifted_sinh
#print axioms shifted_argument
#print axioms interior_weight
#print axioms exterior_exponent
#print axioms exterior_weight
#print axioms low_norm
#print axioms high_product
#print axioms column_nonneg
#print axioms signed_low
#print axioms signed_high
#print axioms scale_index

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
