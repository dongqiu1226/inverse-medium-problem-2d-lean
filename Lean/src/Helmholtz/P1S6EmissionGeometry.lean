import Helmholtz.P1S6EmissionTravel

/-! Lemma 6.3, lines 2513–2555. Class C. Incoming symbols are transverse to the spherical outgoing phase. The fixed direction in the y integration is the output position x, independent of the integration variable. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Emission
open Model Filter
open scoped Topology

def mid (x y : E) := (2:ℝ)⁻¹ • (x+y)

def Zone (m ξ : E) :=
  2 ≤ ‖m‖ ∧ ‖m‖ ≤ 3 ∧ inner ℝ m ξ ≤ -(1/20) ∧ ‖ξ‖ ≤ 2

variable {x y z ξ : E}

theorem middle (h : ‖x-y‖ ≤ 1/32) :
    ‖mid x y - x‖ ≤ 1/64 ∧ ‖mid x y - y‖ ≤ 1/64 := by
  have ha : mid x y - x = (2:ℝ)⁻¹ • (y-x) := by unfold mid; module
  have hb : mid x y - y = (2:ℝ)⁻¹ • (x-y) := by unfold mid; module
  rw [ha,hb,norm_smul,norm_smul,norm_sub_rev y x,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
  constructor <;> linarith

theorem limits {m : E} (h : Zone m ξ) (hm : ‖m-x‖ ≤ 1/64) :
    7/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 4 ∧ inner ℝ x ξ ≤ 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have hh := abs_le.mp ((abs_norm_sub_norm_le m x).trans hm)
  refine ⟨by linarith,by linarith,?_⟩
  have hi := (le_abs_self _).trans ((abs_real_inner_le_norm (x-m) ξ).trans
    (mul_le_mul (by rwa [norm_sub_rev] : ‖x-m‖ ≤ 1/64) hd (norm_nonneg _) (by norm_num)))
  rw [inner_sub_left] at hi
  linarith

theorem separated (hm : Zone (mid x y) ξ) (hy : ‖x-y‖ ≤ 1/32) (hz : ‖z‖ ≤ 1) :
    ‖x‖ ≤ 4 ∧ ‖y‖ ≤ 4 ∧ 1/2 ≤ ‖y-z‖ ∧ ‖y-z‖ ≤ 5 := by
  have hx := limits hm (middle hy).1
  have hv := limits hm (middle hy).2
  exact ⟨hx.2.1,hv.2.1,by linarith [hv.1,norm_sub_norm_le y z],
    by linarith [hv.2.1,norm_sub_le y z]⟩

theorem slope (hm : Zone (mid x y) ξ) (hy : ‖x-y‖ ≤ 1/32) (hz : ‖z‖ ≤ 1) :
    1/16 ≤ fderiv ℝ (phase x z ξ) y x := by
  have hx := limits hm (middle hy).1
  obtain ⟨_,_,hu,hv⟩ := separated hm hy hz
  have h₁ := (le_abs_self _).trans ((abs_real_inner_le_norm (x-y) x).trans
    (mul_le_mul_of_nonneg_right hy (norm_nonneg _)))
  have h₂ := (le_abs_self _).trans ((abs_real_inner_le_norm z x).trans
    (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h₁
  have h₃ : 1 ≤ inner ℝ (y-z) x := by
    rw [inner_sub_left]
    nlinarith [hx.1]
  rw [phase_df]
  have h₄ := travel_df (by linarith : 1/8 < ‖y-z‖) x
  have h₅ : 1/16 ≤ fderiv ℝ travel (y-z) x := by
    apply (mul_le_mul_iff_right₀ (by linarith : 0 < ‖y-z‖)).mp
    linarith
  linarith [hx.2.2]

#print axioms middle
#print axioms limits
#print axioms separated
#print axioms slope
end Emission
end Helmholtz.Instability.P1Flow

