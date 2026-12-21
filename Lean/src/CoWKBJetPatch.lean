import CoFreeNonstationary
import GeWKBError

/-! Paper 1526–1534. The physical field error is estimated via the
two transport equations. The smoothed correction is inserted into the
two-integration argument with a bound independent of ε. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

open Helmholtz.Concentration.BTwo
variable {w b φ a n : ScalarField} {Y : Velocity} {x : Plane} {ε A k : ℝ}

theorem uniform_second_amplitude (hr : ConvolutionRules) {S : Set Plane}
    (hw : LocalWeight w 1) (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b)
    (he : 0 < ε) (ha : 0 ≤ A) (hy : ∀ z ∈ S, ContDiffAt ℝ 1 Y z)
    (hb : ∀ z ∈ S, TransportData Y b z ε A) :
    jetBound Y S 2 (amplitudeCap w A) (asComplex (blend w b ε)) := by
  have hf := (hr w b hs hw.compact hc ε he).1
  have hf' : ContDiff ℝ ∞ (asComplex (blend w b ε)) :=
    Complex.ofRealCLM.contDiff.comp hf
  have hd : ContDiff ℝ 1 (fderiv ℝ (asComplex (blend w b ε))) :=
    hf'.fderiv_right (by change ((2 : ℕ) : WithTop ℕ∞) ≤ ∞; rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  have h := fun z hz ↦ second_amplitude hr hw hs hc he ha (hb z hz)
  refine ⟨?_,?_,?_⟩
  · intro z hz
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (h z hz)),
      (hf'.of_le (by simp)).contDiffAt⟩
  · intro z hz
    exact ⟨(le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (h z hz)),
      hd.contDiffAt.clm_apply (hy z hz)⟩
  · intro z hz
    exact (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (h z hz)

theorem wkb_core (hr : ConvolutionRules) (hw : LocalWeight w 1)
    (hs : ContDiff ℝ ∞ w) (hc : ContDiff ℝ 1 b) (hk : 0 < k)
    (ha : 0 ≤ A) (hb : TransportData Y b x (Real.sqrt k)⁻¹ A)
    (hφ : LocalC φ x) (h₀ : LocalC a x) (hy : Y x = grad φ x) (hn : ‖Y x‖^2 = n x)
    (hd : |laplace φ x| ≤ A) (ht : transfer Y (laplace φ x) a x = 0)
    (hu : transfer Y (laplace φ x) b x = -laplace a x) :
    ‖negativeHelmholtz n k (ansatz φ a (blend w b (Real.sqrt k)⁻¹) k) x‖ ≤
      (2*transportCost A+A*A+4*A*derivativeMass w) / Real.sqrt k := by
  have he := (hr w b hs hw.compact hc _ (inv_pos.mpr (Real.sqrt_pos.mpr hk))).1
  have hl : LocalC (blend w b (Real.sqrt k)⁻¹) x :=
    Filter.Eventually.of_forall (fun _ ↦ (he.of_le (by change ((2 : ℕ) : WithTop ℕ∞) ≤ ∞; rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  rw [wkb_error_norm hφ h₀ hl hy hn ht hk]
  exact matched_scale hr hw hs hc hk ha hb hd hu

#print axioms uniform_second_amplitude
#print axioms wkb_core
end Helmholtz.Paper.WKB
end
