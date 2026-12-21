import GeHolderSplit

/-!
Lemma 5.4, lines 1599–1600, applied to 1483–1493.
Classification C. The same phase π/4 appears on both fields. The
first correction has norm |b|/k for k positive. The estimate is
only needed where the two leading amplitudes are bounded below.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def leading (k t a : ℝ) := wave (k*t+π/4) * (a:ℂ)
def wkb (k t a b : ℝ) :=
  wave (k*t+π/4) * ((a:ℂ) + (b:ℂ)/(Complex.I*(k:ℂ)))

variable {k c B : ℝ}

theorem correction_size (hk : 0 < k) (t a b : ℝ) :
    ‖wkb k t a b - leading k t a‖ = |b|/k := by
  rw [wkb,leading,mul_add,add_sub_cancel_left,norm_mul,wave_norm,one_mul,norm_div,
    norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hk]

theorem lead_channel (k u v a b : ℝ) :
    leading k u a - leading k v b = wave (π/4) * channel a b u v k := by
  rw [leading,leading,channel,wave_add,wave_add]
  ring

theorem lead_low {a b : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b)
    (k u v : ℝ) :
    c^2*gap (k*(u-v))^2 ≤ ‖leading k u a - leading k v b‖^2 := by
  rw [lead_channel,norm_mul,wave_norm,one_mul]
  change _ ≤ intensity (a:ℂ) (b:ℂ) u v k
  rw [real_identity]
  have hh : c^2 ≤ a*b := by
    rw [pow_two]
    exact mul_le_mul ha hb hc.le (hc.le.trans ha)
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans
    (le_add_of_nonneg_left (sq_nonneg _))

theorem wkb_error {t a b : ℝ} {R U : ℂ} (hk : 0 < k) (hb : |b| ≤ B)
    (hU : U = wkb k t a b + R) :
    ‖leading k t a - U‖ ≤ B/k + ‖R‖ := by
  rw [norm_sub_rev,hU,add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add
    ((correction_size hk _ _ _).trans_le (div_le_div_of_nonneg_right hb hk.le)) le_rfl)

theorem wkb_compare {u v a b r q : ℝ} {R S U V : ℂ}
    (hk : 0 < k) (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b)
    (hr : |r| ≤ B) (hq : |q| ≤ B)
    (hU : U = wkb k u a r + R) (hV : V = wkb k v b q + S) :
    c^2*gap (k*(u-v))^2 ≤ 4*(‖U-V‖^2 + (2*B/k)^2 + ‖R‖^2 + ‖S‖^2) := by
  have h₁ := wkb_error hk hr hU
  have h₂ := wkb_error hk hq hV
  have h₃ := show ‖leading k u a - leading k v b‖ ≤ ‖leading k u a - U‖ + ‖U - leading k v b‖ from by
    simpa [dist_eq_norm] using dist_triangle (leading k u a) U (leading k v b)
  have h₄ := show ‖U-leading k v b‖ ≤ ‖U-V‖ + ‖V-leading k v b‖ from by
    simpa [dist_eq_norm] using dist_triangle U V (leading k v b)
  rw [norm_sub_rev V] at h₄
  let X := ‖U-V‖
  let T := 2*B/k
  have ht : ‖leading k u a - leading k v b‖ ≤ X + T + ‖R‖ + ‖S‖ := by
    unfold X T
    rw [show 2*B/k = B/k + B/k by ring]
    linarith
  refine (lead_low hc ha hb k u v).trans ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_)
  change _ ≤ 4*(X^2+T^2+‖R‖^2+‖S‖^2)
  nlinarith only [sq_nonneg (X-T),sq_nonneg (‖R‖-‖S‖),
    sq_nonneg (X+T-‖R‖-‖S‖)]

#print axioms correction_size
#print axioms lead_channel
#print axioms lead_low
#print axioms wkb_error
#print axioms wkb_compare
end Helmholtz.Simple.PhaseLift.Single
end
