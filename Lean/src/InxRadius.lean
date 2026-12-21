import InxLogTail

/-!
TeX 184–190 and 2061. One integer frequency works for the entire
continuous window. A, and the constant hidden in the upper bound
for N, are fixed before K and δ and are independent of either.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Radial Helmholtz.Simple.CircularData

def budget (δ : ℝ) := Real.log (Real.exp 1 + 1/δ)

def radiusQ (K δ : ℝ) :=
  K + budget δ / Real.log (Real.exp 1 + budget δ/K)

theorem logFloor {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (Real.exp 1 + x) := by
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  exact le_add_of_nonneg_right hx

theorem logHalf {v : ℝ} (hv : 0 < v) : Real.log v ≤ v/2 := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have ht := Real.log_le_sub_one_of_pos hs
  have he : 2 * Real.log (Real.sqrt v) = Real.log v := by
    rw [two_mul,← Real.log_mul hs.ne' hs.ne',← sq,Real.sq_sqrt hv.le]
  nlinarith [sq_nonneg (Real.sqrt v - 2),Real.sq_sqrt hv.le]

theorem budget_pos {δ : ℝ} (hδ : 0 < δ) : 0 < budget δ :=
  zero_lt_one.trans_le (logFloor (by positivity))

theorem radius_ge {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) : K ≤ radiusQ K δ := by
  have hL := budget_pos hδ
  have hv := zero_lt_one.trans_le (logFloor (show 0 ≤ budget δ/K by positivity))
  exact le_add_of_nonneg_right (div_nonneg hL.le hv.le)

theorem denominator_control {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    Real.log (Real.exp 1 + budget δ/K) ≤ 2 * logWeight (radiusQ K δ) K := by
  let u := budget δ/K
  let v := Real.log (Real.exp 1 + u)
  let t := radiusQ K δ/K
  have hu : 0 < u := div_pos (budget_pos hδ) hK
  have hv : 1 ≤ v := logFloor hu.le
  have hp := zero_lt_one.trans_le hv
  have ht : 0 < t := div_pos (hK.trans_le (radius_ge hK hδ)) hK
  have he : v*t = v + u := by
    change v * ((K + budget δ/v)/K) = v + budget δ/K
    field_simp <;> ring
  have hi : Real.exp 1 + u ≤ v*(Real.exp 1+t) := by
    rw [mul_add,he]
    linarith [le_mul_of_one_le_left (Real.exp_pos 1).le hv]
  have hb : v ≤ Real.log v + Real.log (Real.exp 1 + t) := by
    rw [← Real.log_mul hp.ne' (by positivity)]
    exact Real.log_le_log (by positivity) hi
  change v ≤ 2 * Real.log (Real.exp 1 + t)
  linarith [logHalf hp]

theorem radius_budget {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    budget δ ≤ 2 * (radiusQ K δ * logWeight (radiusQ K δ) K) := by
  let v := Real.log (Real.exp 1 + budget δ/K)
  have hp : 0 < v := zero_lt_one.trans_le
    (logFloor (div_nonneg (budget_pos hδ).le hK.le))
  have he : radiusQ K δ * v = K*v+budget δ := by
    change (K+budget δ/v) * v = _
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
  have hh : v ≤ 2*logWeight (radiusQ K δ) K := denominator_control hK hδ
  have hq := hK.trans_le (radius_ge hK hδ)
  linarith [mul_le_mul_of_nonneg_left hh hq.le,mul_pos hK hp]

def choice (K₀ B C : ℝ) :=
  Real.exp 4 + (2*freeC*B)^2 / K₀ + 8*(1+Real.log (max C 1))

def orderN (K₀ B C K δ : ℝ) :=
  ⌈choice K₀ B C * radiusQ K δ⌉₊

theorem choice_limits {K₀ : ℝ} (h₀ : 0 < K₀) (B C : ℝ) :
    Real.exp 4 ≤ choice K₀ B C ∧
    (2*freeC*B)^2 / K₀ ≤ choice K₀ B C ∧
    8*(1+Real.log (max C 1)) ≤ choice K₀ B C := by
  have hl := Real.log_nonneg (le_max_right C 1)
  have h₁ := Real.exp_pos 4
  have hp : 0 ≤ (2*freeC*B)^2 / K₀ := by positivity
  unfold choice
  constructor
  · linarith
  constructor <;> linarith

theorem choice_pos {K₀ : ℝ} (h₀ : 0 < K₀) (B C : ℝ) : 0 < choice K₀ B C :=
  (Real.exp_pos _).trans_le (choice_limits h₀ B C).1

theorem cutoff_order {K₀ K δ : ℝ} (h₀ : 0 < K₀) (hK : K₀ ≤ K) (hδ : 0 < δ)
    (B C : ℝ) :
    let N := orderN K₀ B C K δ
    1 ≤ N ∧ (2*freeC*B)^2 ≤ (N:ℝ) ∧ Real.exp 4*K ≤ (N:ℝ) ∧
    (N:ℝ) ≤ (choice K₀ B C + K₀⁻¹)*radiusQ K δ := by
  let A := choice K₀ B C
  let Q := radiusQ K δ
  let N := orderN K₀ B C K δ
  obtain ⟨he,hm,_⟩ := choice_limits h₀ B C
  have hv := h₀.trans_le hK
  have hq : K ≤ Q := radius_ge hv hδ
  have hp := hv.trans_le hq
  have ha : 0 < A := choice_pos h₀ B C
  have hn : A * Q ≤ (N:ℝ) := Nat.le_ceil _
  have hm' : (2*freeC*B)^2 ≤ A*K₀ := (div_le_iff₀ h₀).mp hm
  have ht : (N:ℝ) < A * Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hc : 1 ≤ K₀⁻¹ * Q := by
    rw [inv_mul_eq_div,le_div_iff₀ h₀,one_mul]
    exact hK.trans hq
  refine ⟨Nat.ceil_pos.mpr (mul_pos ha hp),
    hm'.trans ((mul_le_mul_of_nonneg_left (hK.trans hq) ha.le).trans hn),
    (mul_le_mul he hq hv.le ha.le).trans hn,?_⟩
  change (N:ℝ) ≤ (A+K₀⁻¹)*Q
  rw [add_mul]
  linarith

theorem order_weight {K₀ K δ : ℝ} (h₀ : 0 < K₀) (hK : K₀ ≤ K) (hδ : 0 < δ)
    (B C : ℝ) :
    let N := orderN K₀ B C K δ
    Real.log (max C 1) + budget δ ≤ N * logWeight N K / 4 := by
  let A := choice K₀ B C
  let Q := radiusQ K δ
  let N := orderN K₀ B C K δ
  let c := Real.log (max C 1)
  have hc : 0 ≤ c := Real.log_nonneg (le_max_right _ _)
  have hk := h₀.trans_le hK
  have hq : 0 < Q := hk.trans_le (radius_ge hk hδ)
  have hp : 0 < A := choice_pos h₀ B C
  have hA : 8*(1+c) ≤ A := (choice_limits h₀ B C).2.2
  have hn : A * Q ≤ (N:ℝ) := Nat.le_ceil _
  have ht : Q ≤ (N:ℝ) :=
    (le_mul_of_one_le_left hq.le (by linarith : 1 ≤ A)).trans hn
  have hw : logWeight Q K ≤ logWeight N K :=
    Real.log_le_log (by positivity)
      (add_le_add le_rfl (div_le_div_of_nonneg_right ht hk.le))
  have hv : 1 ≤ logWeight Q K := logFloor (by positivity)
  have hL : 1 ≤ budget δ := logFloor (by positivity)
  have hb : budget δ ≤ 2*(Q * logWeight Q K) := radius_budget hk hδ
  change c + budget δ ≤ (N:ℝ) * logWeight N K / 4
  calc
    _ ≤ (1+c)*budget δ := by nlinarith
    _ ≤ (1+c)*(2*(Q * logWeight Q K)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (8*(1+c)*Q)*logWeight Q K / 4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul ((mul_le_mul_of_nonneg_right hA hq.le).trans hn) hw
        (by linarith) (by positivity)) (by norm_num)

theorem loss_absorbed {K₀ K δ : ℝ} (h₀ : 0 < K₀) (hK : K₀ ≤ K) (hδ : 0 < δ)
    (B C : ℝ) :
    C * loss (orderN K₀ B C K δ) K ≤ δ := by
  let N := orderN K₀ B C K δ
  have he := order_weight h₀ hK hδ B C
  have hc := zero_lt_one.trans_le (le_max_right C 1)
  have hl : Real.log (1/δ) ≤ budget δ :=
    Real.log_le_log (by positivity) (le_add_of_nonneg_left (Real.exp_pos 1).le)
  have hb : Real.log (max C 1) + -((N:ℝ) * logWeight N K / 4) ≤ Real.log δ := by
    rw [one_div,Real.log_inv] at hl
    change Real.log (max C 1) + budget δ ≤ (N:ℝ)*logWeight N K / 4 at he
    linarith
  calc
    _ ≤ max C 1 * Real.exp (-((N:ℝ)*logWeight N K/4)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ = Real.exp (Real.log (max C 1) + -((N:ℝ)*logWeight N K/4)) := by
      rw [Real.exp_add,Real.exp_log hc]
    _ ≤ δ := (Real.exp_le_exp.mpr hb).trans_eq (Real.exp_log hδ)

theorem order_power {K₀ K δ : ℝ} (h₀ : 0 < K₀) (hK : K₀ ≤ K) (hδ : 0 < δ)
    (B C : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (choice K₀ B C + K₀⁻¹)^(-s) * (radiusQ K δ)^(-s) ≤
      (orderN K₀ B C K δ : ℝ)^(-s) := by
  obtain ⟨hn,_,_,hb⟩ := cutoff_order h₀ hK hδ B C
  have hp : 0 < (orderN K₀ B C K δ : ℝ) := by
    exact_mod_cast (show 0 < orderN K₀ B C K δ from hn)
  have hq := (h₀.trans_le hK).trans_le (radius_ge (h₀.trans_le hK) hδ)
  have ha := choice_pos h₀ B C
  rw [← Real.mul_rpow (by positivity) hq.le]
  exact Real.rpow_le_rpow_of_nonpos hp hb (neg_nonpos.mpr hs)

#print axioms logFloor
#print axioms logHalf
#print axioms budget_pos
#print axioms radius_ge
#print axioms denominator_control
#print axioms radius_budget
#print axioms choice_limits
#print axioms choice_pos
#print axioms cutoff_order
#print axioms order_weight
#print axioms loss_absorbed
#print axioms order_power

end Helmholtz.Optimality.AngularParity.Disk.LogTail
end
