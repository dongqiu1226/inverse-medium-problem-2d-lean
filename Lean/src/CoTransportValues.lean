import CoTransportCancellation

/-! Paper 1519–1521. Zeroth and first derivative estimates follow from
the mass one property, including the derivative in the transport direction. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

variable {w b : ScalarField} {Y : Velocity} {x : Plane} {ε A : ℝ}

theorem blend_error (hw : LocalWeight w 1) (hc : Continuous b) (he : 0 < ε)
    (ha : 0 ≤ A) (hb : TransportData Y b x ε A) :
    |blend w b ε x - b x| ≤ A*ε := by
  have h : Continuous (fun z : Plane ↦ b (x-ε • z)) :=
    hc.comp (by fun_prop : Continuous (fun z : Plane ↦ x-ε • z))
  rw [blend,hw.sub_const h,← Real.norm_eq_abs]
  apply hw.norm_bound (h.sub continuous_const)
  intro z hz
  have ht := dilated_ball he x hz
  rw [Real.norm_eq_abs]
  exact (hb.2.2 _ ht).2.2.2.1.trans (mul_le_mul_of_nonneg_left ht ha)

theorem blend_gradient (hr : ConvolutionRules) (hw : LocalWeight w 1)
    (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b) (he : 0 < ε)
    (hb : TransportData Y b x ε A) (v : Plane) :
    |fderiv ℝ (blend w b ε) x v| ≤ A*‖v‖ := by
  have hf := hc.continuous_fderiv one_ne_zero
  have h : Continuous (fun z : Plane ↦ fderiv ℝ b (x-ε • z) v) :=
    (hf.comp (by fun_prop : Continuous (fun z : Plane ↦ x-ε • z))).clm_apply continuous_const
  rw [((hr w b hs hw.compact hc ε he).2 x v).1,← Real.norm_eq_abs]
  apply hw.norm_bound h
  intro z hz
  exact ((fderiv ℝ b _).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hb.2.2 _ (dilated_ball he x hz)).2.1 (norm_nonneg _))

theorem blend_transport_error (hr : ConvolutionRules) (hw : LocalWeight w 1)
    (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b) (he : 0 < ε)
    (ha : 0 ≤ A) (hb : TransportData Y b x ε A) :
    |transport Y (blend w b ε) x - transport Y b x| ≤ transportCost A * ε := by
  have hf := hc.continuous_fderiv one_ne_zero
  have h : Continuous (fun z : Plane ↦ fderiv ℝ b (x-ε • z) (Y x)) :=
    (hf.comp (by fun_prop : Continuous (fun z : Plane ↦ x-ε • z))).clm_apply continuous_const
  unfold transport
  rw [((hr w b hs hw.compact hc ε he).2 x (Y x)).1,hw.sub_const h,← Real.norm_eq_abs]
  apply hw.norm_bound (h.sub continuous_const)
  intro z hz
  rw [Real.norm_eq_abs]
  exact commutator_increment ha hb (dilated_ball he x hz)

#print axioms blend_error
#print axioms blend_gradient
#print axioms blend_transport_error
end Helmholtz.Paper.WKB
end
