import CoWKBIntegrate

/-! Paper 1540. Restoring the unsmoothed amplitude changes the observation
by O(k^(-3/2)) pointwise. Use the exact phase from GeFieldSignal. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.ContinuousBand
open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

theorem restore_order {k B t a b c : ℝ} (hk : 0 < k)
    (h : |c-b| ≤ B*(Real.sqrt k)⁻¹) :
    ‖wkb k t a c - wkb k t a b‖ ≤ B/(k*Real.sqrt k) := by
  have hw : ‖wave (k*t+Real.pi/4)‖ = 1 := by
    simp [wave,Complex.norm_exp,Complex.mul_re]
  unfold wkb
  rw [← mul_sub,add_sub_add_left_eq_sub,← sub_div,← Complex.ofReal_sub,
    norm_mul,hw,one_mul,norm_div,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hk]
  refine (div_le_div_of_nonneg_right h hk.le).trans_eq ?_
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev, mul_assoc]

theorem wkb_value {k A B t a b : ℝ} (hk : 1 ≤ k) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    ‖wkb k t a b‖ ≤ A+B := by
  have hk' : 0 < k := by linarith
  have hw : ‖wave (k*t+Real.pi/4)‖ = 1 := by
    simp [wave,Complex.norm_exp,Complex.mul_re]
  rw [wkb,norm_mul,hw,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hk']
  exact add_le_add ha ((div_le_self (abs_nonneg _) hk).trans hb)

def restored (k : ℝ) (τ a b : Phase) (U : Signal) : Signal :=
  fun s t ↦ U s t - wkb k (τ s t) (a s t) (b s t)

theorem recovered_expansion {E : Set Pair} {k c B : ℝ} {τ a b : Phase} {U : Signal}
    (ha : ∀ z ∈ E, c ≤ a z.1 z.2) (hb : ∀ z ∈ E, |b z.1 z.2| ≤ B) :
    expansionOn E k c B τ a b U (restored k τ a b U) := by
  intro z hz
  refine ⟨ha z hz,hb z hz,?_⟩
  unfold restored
  abel

theorem restore_error {k D : ℝ} {τ a b c : Phase} {U : Signal} {v : ℂ} {z : Pair}
    (hk : 0 < k) (hb : |c z.1 z.2-b z.1 z.2| ≤ D*(Real.sqrt k)⁻¹)
    (he : U z.1 z.2 = wkb k (τ z.1 z.2) (a z.1 z.2) (c z.1 z.2) - v) :
    ‖restored k τ a b U z.1 z.2‖ ≤ ‖v‖ + D/(k*Real.sqrt k) := by
  unfold restored
  rw [he,sub_right_comm]
  apply (norm_sub_le _ _).trans
  rw [add_comm]
  exact add_le_add le_rfl (restore_order hk hb)

#print axioms restore_order
#print axioms wkb_value
#print axioms recovered_expansion
#print axioms restore_error
end Helmholtz.Paper.WKB
end
