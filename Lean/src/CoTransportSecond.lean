import CoTransportValues

/-! Paper 1521–1525. Unlike the Hessian, its contraction with the
transport direction is bounded without a loss. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

variable {w b : ScalarField} {Y : Velocity} {x : Plane} {ε A : ℝ}

theorem directional_hessian (hr : ConvolutionRules) (hw : LocalWeight w 1)
    (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b) (he : 0 < ε)
    (u v : Plane) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ y, ‖y-x‖ ≤ ε → |fderiv ℝ b y v - fderiv ℝ b x v| ≤ D) :
    |fderiv ℝ (fderiv ℝ (blend w b ε)) x u v| ≤ ε⁻¹ * (derivativeMass w * ‖u‖ * D) := by
  have hf := hc.continuous_fderiv (by simp)
  have h : Continuous (fun z : Plane ↦ fderiv ℝ b (x-ε • z) v - fderiv ℝ b x v) :=
    ((hf.comp (by fun_prop : Continuous (fun z : Plane ↦ x-ε • z))).clm_apply
      continuous_const).sub continuous_const
  rw [((hr w b hs hw.compact hc ε he).2 x v).2 u,abs_mul,abs_of_pos (inv_pos.mpr he)]
  exact mul_le_mul_of_nonneg_left
    (derivative_estimate hw hs h hd (fun z hz ↦ hb _ (dilated_ball he x hz)) u)
    (inv_pos.mpr he).le

theorem ordinary_hessian (hr : ConvolutionRules) (hw : LocalWeight w 1)
    (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b) (he : 0 < ε)
    (ha : 0 ≤ A) (hb : TransportData Y b x ε A) (u v : Plane) :
    |fderiv ℝ (fderiv ℝ (blend w b ε)) x u v| ≤
      (2*A*derivativeMass w/ε)*‖u‖*‖v‖ := by
  rw [show 2*A*derivativeMass w/ε*‖u‖*‖v‖ =
    ε⁻¹ * (derivativeMass w * ‖u‖ * (2*A*‖v‖)) by ring]
  apply directional_hessian hr hw hs hc he u v (by positivity)
  intro y hy
  have aux (z : Plane) (hz : ‖z-x‖ ≤ ε) : ‖fderiv ℝ b z v‖ ≤ A*‖v‖ :=
    ((fderiv ℝ b z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hb.2.2 z hz).2.1 (norm_nonneg _))
  rw [← Real.norm_eq_abs]
  refine (norm_sub_le _ _).trans ?_
  linarith [aux y hy,aux x (by simpa using he.le)]

theorem improved_hessian (hr : ConvolutionRules) (hw : LocalWeight w 1)
    (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b) (he : 0 < ε)
    (ha : 0 ≤ A) (hb : TransportData Y b x ε A) (u : Plane) :
    |fderiv ℝ (fderiv ℝ (blend w b ε)) x u (Y x)| ≤
      derivativeMass w * transportCost A * ‖u‖ := by
  have h0 := mul_nonneg (show 0 ≤ transportCost A from add_nonneg (mul_self_nonneg _) ha) he.le
  refine (directional_hessian hr hw hs hc he u (Y x) h0
    (fun y hy ↦ commutator_increment ha hb hy)).trans_eq ?_
  field_simp

#print axioms directional_hessian
#print axioms ordinary_hessian
#print axioms improved_hessian
end Helmholtz.Paper.WKB
end
