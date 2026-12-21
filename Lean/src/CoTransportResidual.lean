import CoTransportGradient

/-! Paper 1510 and 1527. Cancellation after substituting bε instead of b.
In the second transport equation the coefficient is 1/(ik), not i/k. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

variable {w a b : ScalarField} {Y : Velocity} {x : Plane} {ε k A : ℝ}

def transfer (Y : Velocity) (d : ℝ) (b : ScalarField) (x : Plane) :=
  2*transport Y b x + d*b x

def amplitudeError (Y : Velocity) (d k : ℝ) (a c : ScalarField) (x : Plane) : ℂ :=
  -((laplace a x + transfer Y d c x:ℝ):ℂ) -
    (laplace c x:ℂ)/(Complex.I*(k:ℂ))

theorem replace_transport (hr : ConvolutionRules) (hw : LocalWeight w 1)
    (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b) (he : 0 < ε)
    (ha : 0 ≤ A) (hb : TransportData Y b x ε A) {d : ℝ} (hd : |d| ≤ A)
    (ht : transfer Y d b x = -laplace a x) :
    |laplace a x + transfer Y d (blend w b ε) x| ≤ (2*transportCost A+A*A)*ε := by
  have heq : laplace a x + transfer Y d (blend w b ε) x =
      2*(transport Y (blend w b ε) x-transport Y b x) + d*(blend w b ε x-b x) := by
    unfold transfer at ht ⊢
    linarith
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),add_mul,
    mul_assoc 2,mul_assoc A]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (blend_transport_error hr hw hs hc he ha hb) (by norm_num))
    (mul_le_mul hd (blend_error hw hc.continuous he ha hb) (abs_nonneg _) ha)

theorem error_estimate (hr : ConvolutionRules) (hw : LocalWeight w 1)
    (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b) (he : 0 < ε)
    (ha : 0 ≤ A) (hb : TransportData Y b x ε A) {d : ℝ} (hd : |d| ≤ A)
    (ht : transfer Y d b x = -laplace a x) (hk : 0 < k) :
    ‖amplitudeError Y d k a (blend w b ε) x‖ ≤
      (2*transportCost A+A*A)*ε + 4*A*derivativeMass w/ε/k := by
  unfold amplitudeError
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_div,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hk]
  exact add_le_add (replace_transport hr hw hs hc he ha hb hd ht)
    (div_le_div_of_nonneg_right (laplace_blend hr hw hs hc he ha hb) hk.le)

theorem matched_scale (hr : ConvolutionRules) (hw : LocalWeight w 1)
    (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b) (hk : 0 < k)
    (ha : 0 ≤ A) (hb : TransportData Y b x (Real.sqrt k)⁻¹ A)
    {d : ℝ} (hd : |d| ≤ A) (ht : transfer Y d b x = -laplace a x) :
    ‖amplitudeError Y d k a (blend w b (Real.sqrt k)⁻¹) x‖ ≤
      (2*transportCost A+A*A+4*A*derivativeMass w) / Real.sqrt k := by
  have hq := Real.sqrt_pos.mpr hk
  refine (error_estimate hr hw hs hc (inv_pos.mpr hq) ha hb hd ht hk).trans_eq ?_
  field_simp
  nlinarith [congrArg (fun t : ℝ ↦ 4*A*derivativeMass w*t) (Real.sq_sqrt hk.le)]

#print axioms replace_transport
#print axioms error_estimate
#print axioms matched_scale
end Helmholtz.Paper.WKB
end
