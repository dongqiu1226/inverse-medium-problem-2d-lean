import Helmholtz.P1S4ResDiff

/-! Lemma 4.4, C. Linear growth of a coefficient difference
is paid by the actual L² first moment of the incident state.
In particular we need no bound on its support in position. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces
open scoped Real
namespace Helmholtz.P1S4Resolvent

def Moment (p : Plane) (f : State) (D : ℝ) : Prop :=
  ∃ u : State, ‖u‖ ≤ D ∧ ∀ᵐ x ∂volume, ‖u x‖ = ‖x-p‖ * ‖f x‖

variable {p : Plane} {f : State} {D E : ℝ}

theorem Moment.multiply {a b : Plane → ℝ} {A B : Op}
    (hf : Moment p f D) (ha : Multiplier a A) (hb : Multiplier b B) (he : 0 ≤ E)
    (h : ∀ x, |a x - b x| ≤ E*‖x-p‖) :
    ‖(A-B) f‖ ≤ E*D := by
  obtain ⟨u,hu,h₁⟩ := hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu he)
  rw [sub_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (A f) (B f),ha f,hb f,h₁] with x h₂ h₃ h₄ h₅
  rw [h₂,Pi.sub_apply,h₃,h₄,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,h₅,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem sqrt_diff {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a-b| / Real.sqrt c := by
  have hp : 0 < Real.sqrt c := by positivity
  rw [le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt ha).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg b))) (abs_nonneg _)).trans_eq ?_
  nth_rw 1 [← abs_of_nonneg (show 0 ≤ Real.sqrt a + Real.sqrt b by positivity)]
  rw [← abs_mul,mul_comm,← sq_sub_sq,Real.sq_sqrt (hc.le.trans ha),Real.sq_sqrt (hc.le.trans hb)]

#print axioms Moment.multiply
#print axioms sqrt_diff
end Helmholtz.P1S4Resolvent
end
