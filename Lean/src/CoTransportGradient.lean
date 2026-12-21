import CoTransportSecond
import GeWKBLaplace

/-! Paper 1519–1525. The identity for D(Yb) includes DY. All
directional bounds are converted to operator norm bounds on the physical plane. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

variable {w b : ScalarField} {Y : Velocity} {x : Plane} {ε A : ℝ}

theorem transport_chain {a : ScalarField} (hc : ContDiff ℝ ∞ a)
    (hy : DifferentiableAt ℝ Y x) (v : Plane) :
    fderiv ℝ (transport Y a) x v = fderiv ℝ (fderiv ℝ a) x v (Y x) +
      fderiv ℝ a x (fderiv ℝ Y x v) := by
  have ha : DifferentiableAt ℝ (fderiv ℝ a) x :=
    (hc.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  have hd := ha.hasFDerivAt.clm_apply hy.hasFDerivAt
  unfold transport
  rw [hd.fderiv]
  simp [add_comm]

theorem gradient_transport (hr : ConvolutionRules) (hw : LocalWeight w 1)
    (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b) (he : 0 < ε)
    (ha : 0 ≤ A) (hb : TransportData Y b x ε A) :
    ‖fderiv ℝ (transport Y (blend w b ε)) x‖ ≤
      derivativeMass w * transportCost A + A*A := by
  have hm := derivative_mass_nonneg w
  have h0 : 0 ≤ transportCost A := add_nonneg (mul_self_nonneg _) ha
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [transport_chain (hr w b hs hw.compact hc ε he).1 hb.1,Real.norm_eq_abs,add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add (improved_hessian hr hw hs hc he ha hb u)
  refine (blend_gradient hr hw hs hc he hb (fderiv ℝ Y x u)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (((fderiv ℝ Y x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hb.2.1 (norm_nonneg _))) ha

theorem hessian_blend (hr : ConvolutionRules) (hw : LocalWeight w 1)
    (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b) (he : 0 < ε)
    (ha : 0 ≤ A) (hb : TransportData Y b x ε A) :
    ‖fderiv ℝ (fderiv ℝ (blend w b ε)) x‖ ≤ 2*A*derivativeMass w/ε := by
  have hm := derivative_mass_nonneg w
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Real.norm_eq_abs]
  exact ordinary_hessian hr hw hs hc he ha hb u v

theorem laplace_blend (hr : ConvolutionRules) (hw : LocalWeight w 1)
    (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b) (he : 0 < ε)
    (ha : 0 ≤ A) (hb : TransportData Y b x ε A) :
    |laplace (blend w b ε) x| ≤ 4*A*derivativeMass w/ε := by
  exact (laplace_abs (hessian_blend hr hw hs hc he ha hb)).trans_eq (by ring)

#print axioms transport_chain
#print axioms gradient_transport
#print axioms hessian_blend
#print axioms laplace_blend
end Helmholtz.Paper.WKB
end
