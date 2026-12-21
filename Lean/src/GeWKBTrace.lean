import GeWKBPolarJet

/-!
Lemma 5.2, lines 1508–1514. Classification C.
The first derivative terms cancel in the conformal polar identity.
The remaining Cartesian trace carries the factor 1/n exactly.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {X : ChartMap} {j : Polar} {s θ : ℝ} {f : ScalarField}

theorem radial_eval (h : PolarAt X j s θ) (hf : SmoothField f (X s θ)) :
    radial (polarValue X f) s θ = fderiv ℝ f (X s θ) (radial X s θ) :=
  along_curve hf.1.self_of_nhds h.unit.self_of_nhds

theorem radial_second (h : PolarAt X j s θ) (hf : SmoothField f (X s θ)) :
    radial (radial (polarValue X f)) s θ =
      fderiv ℝ (fderiv ℝ f) (X s θ) (radial X s θ) (radial X s θ) +
      fderiv ℝ f (X s θ) (radial (radial X) s θ) :=
  along_twice hf.1 hf.2 h.unit
    (horizontal (H := radial X) h.1.radial.1).differentiableAt.hasDerivAt

theorem angular_eval (h : PolarAt X j s θ) (hf : SmoothField f (X s θ)) :
    angular (polarValue X f) s θ = fderiv ℝ f (X s θ) (angular X s θ) :=
  along_curve hf.1.self_of_nhds h.circle.self_of_nhds

theorem angular_second (h : PolarAt X j s θ) (hf : SmoothField f (X s θ)) :
    angular (angular (polarValue X f)) s θ =
      fderiv ℝ (fderiv ℝ f) (X s θ) (angular X s θ) (angular X s θ) +
      fderiv ℝ f (X s θ) (angular (angular X) s θ) :=
  along_twice hf.1 hf.2 h.circle
    (vertical (H := angular X) h.1.angular.1).differentiableAt.hasDerivAt

theorem polar_trace (h : PolarAt X j s θ) (hj : 0 < j s θ) (hf : SmoothField f (X s θ)) :
    lap j (polarValue X f) s θ = ‖radial X s θ‖^2 * laplace f (X s θ) := by
  rw [lap,radial_second h hf,angular_second h hf,radial_eval h hf,
    angular_eval h hf,h.transverse,h.at_point,← frame_trace]
  simp only [jac,invSq,drift,map_add,map_smul,map_neg,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp
  <;> ring

theorem polar_laplace {n : ℝ} (h : PolarAt X j s θ) (hj : 0 < j s θ)
    (hs : n*‖radial X s θ‖^2 = 1) (hf : SmoothField f (X s θ)) :
    laplace f (X s θ) = n*lap j (polarValue X f) s θ := by
  rw [polar_trace h hj hf,← mul_assoc,hs,one_mul]

#print axioms radial_eval
#print axioms radial_second
#print axioms angular_eval
#print axioms angular_second
#print axioms polar_trace
#print axioms polar_laplace
end Helmholtz.Paper.WKB
end
