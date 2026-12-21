import CoTransportResidual

/-! Paper 1532–1534. The second amplitude needs two Y derivatives and
has only one uniform ambient derivative. The quantity Y(Y bε)
is controlled by the preceding commutator bound. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

abbrev Amplitude := Plane → ℂ

def alongY (Y : Velocity) (a : Amplitude) (z : Plane) :=
  fderiv ℝ a z (Y z)

def asComplex (a : ScalarField) : Amplitude := fun z ↦ (a z:ℂ)

theorem complex_along (a : ScalarField) (Y : Velocity) (z : Plane)
    (ha : DifferentiableAt ℝ a z) :
    alongY Y (asComplex a) z = (transport Y a z:ℂ) := by
  have he := (Complex.ofRealCLM.hasFDerivAt.comp z ha.hasFDerivAt).fderiv
  unfold alongY asComplex transport
  rw [show (fun t ↦ (a t:ℂ)) = Complex.ofRealCLM ∘ a by rfl,he]
  rfl

theorem complex_along_twice (a : ScalarField) (Y : Velocity)
    (ha : ContDiff ℝ ∞ a) {z : Plane} (hy : DifferentiableAt ℝ Y z) :
    alongY Y (alongY Y (asComplex a)) z = (transport Y (transport Y a) z:ℂ) := by
  have he : alongY Y (asComplex a) = asComplex (transport Y a) :=
    funext (fun x ↦ complex_along a Y x (ha.differentiable (by simp) x))
  have hD : DifferentiableAt ℝ (fderiv ℝ a) z :=
    (ha.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
  rw [he]
  exact complex_along _ _ _ (hD.clm_apply hy)

def amplitudeCap (w : ScalarField) (A : ℝ) :=
  A + A*A + (derivativeMass w * transportCost A + A*A)*A

theorem second_amplitude (hr : ConvolutionRules) {w b : ScalarField}
    {Y : Velocity} {x : Plane} {ε A : ℝ}
    (hw : LocalWeight w 1) (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b)
    (he : 0 < ε) (ha : 0 ≤ A) (hb : TransportData Y b x ε A) :
    let c := asComplex (blend w b ε)
    ‖c x‖ + ‖alongY Y c x‖ + ‖alongY Y (alongY Y c) x‖ ≤ amplitudeCap w A := by
  have h0 := (hr w b hs hw.compact hc ε he).1
  have hy := (hb.2.2 x (by simpa using he.le)).2.2.1
  have hm := derivative_mass_nonneg w
  have ht : 0 ≤ transportCost A := add_nonneg (mul_self_nonneg _) ha
  dsimp only
  rw [complex_along_twice _ Y h0 hb.1,complex_along _ Y x (h0.differentiable (by simp) x)]
  simp only [asComplex,Complex.norm_real]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · apply hw.norm_bound (show Continuous (fun z : Plane ↦ b (x-ε • z)) from
      hc.continuous.comp (by fun_prop))
    intro z hz
    rw [Real.norm_eq_abs]
    exact (hb.2.2 _ (dilated_ball he x hz)).1
  · rw [Real.norm_eq_abs]
    exact (blend_gradient hr hw hs hc he hb (Y x)).trans (mul_le_mul_of_nonneg_left hy ha)
  · apply ((fderiv ℝ (transport Y (blend w b ε)) x).le_opNorm _).trans
    exact mul_le_mul (gradient_transport hr hw hs hc he ha hb) hy (norm_nonneg _) (by positivity)

#print axioms complex_along
#print axioms complex_along_twice
#print axioms second_amplitude
end Helmholtz.Paper.WKB
end
