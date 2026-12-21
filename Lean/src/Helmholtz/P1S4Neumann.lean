import Helmholtz.Interfaces

/-! Lemma 4.2, lines 895–898, C. A fixed point identity
for the Green operator, with a selfadjointness argument that
does not require the two factors to commute. -/
noncomputable section
open ContinuousLinearMap Helmholtz.Interfaces
open scoped InnerProduct
namespace Helmholtz.P1S4Resolvent

def Green (K V : Op) := Ring.inverse (1 - K * V) * K

variable {c C : ℝ} {K V : Op}

theorem fixed (hc : 0 < c) (hC : 0 < C)
    (hk : ‖K‖ ≤ C⁻¹) (hv : ‖V‖ ≤ C-c) :
    Green K V = K + K * V * Green K V := by
  have h : ‖K * V‖ < 1 := by
    refine ((norm_mul_le _ _).trans (mul_le_mul hk hv (norm_nonneg _) (by positivity))).trans_lt ?_
    exact (inv_mul_lt_iff₀ hC).mpr (by linarith)
  have he : (1 - K*V) * Green K V = K := by
    rw [Green,← mul_assoc,Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one h),one_mul]
  rw [sub_mul,one_mul] at he
  exact sub_eq_iff_eq_add.mp he

theorem green_norm (hc : 0 < c) (hC : 0 < C)
    (hk : ‖K‖ ≤ C⁻¹) (hv : ‖V‖ ≤ C-c) :
    ‖Green K V‖ ≤ c⁻¹ := by
  have he := fixed hc hC hk hv
  have h : ‖Green K V‖ ≤ C⁻¹ * (1+(C-c)*‖Green K V‖) := by
    calc
      _ = ‖K + K * V * Green K V‖ := congrArg _ he
      _ ≤ ‖K‖ + ‖K * V * Green K V‖ := norm_add_le _ _
      _ ≤ C⁻¹ + (C⁻¹ * (C-c))*‖Green K V‖ := add_le_add hk
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul hk hv (norm_nonneg _) (by positivity)))
          (norm_nonneg _)))
      _ = _ := by ring
  rw [le_inv_mul_iff₀ hC] at h
  rw [← one_div,le_div_iff₀ hc]
  linarith

set_option maxHeartbeats 650000 in
theorem green_adjoint (hc : 0 < c) (hC : 0 < C)
    (hk : ‖K‖ ≤ C⁻¹) (hv : ‖V‖ ≤ C-c) (h₁ : K† = K) (h₂ : V† = V) :
    (Green K V)† = Green K V := by
  have h := fixed hc hC hk hv
  have h' := congrArg (star : Op → Op) h
  rw [star_add,star_mul,star_mul,star_eq_adjoint,star_eq_adjoint,star_eq_adjoint,h₁,h₂] at h'
  let R := Green K V
  have h₃ : R† * V * R = R† * V * K + R† * V * K * V * R := by
    calc
      _ = R† * V * (K + K * V * R) := congrArg (R† * V * ·) h
      _ = _ := by simp only [mul_add,mul_assoc]
  have h₄ : R† * V * R = K * V * R + R† * V * K * V * R := by
    calc
      _ = (K + R† * (V * K)) * V * R := congrArg (fun Z => Z * V * R) h'
      _ = _ := by simp only [add_mul,mul_assoc]
  have h₅ := add_right_cancel (h₃.symm.trans h₄)
  rw [← mul_assoc] at h'
  exact h'.trans ((congrArg (K + ·) h₅).trans h.symm)

#print axioms fixed
#print axioms green_norm
#print axioms green_adjoint
end Helmholtz.P1S4Resolvent
end
