import GeWKBCurve

/-!
Lemma 5.2, line 1512. Classification A/C.
Schwarz symmetry is applied to the chart itself. Mixed derivative
commutation is not a geometric input.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {X : ChartMap} {s θ : ℝ}

theorem SmoothChart.jet (hx : SmoothChart X s θ) :
    DifferentiableAt ℝ (fderiv ℝ (Function.uncurry X)) (s,θ) :=
  (show ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry X)) (s,θ) from
    hx.2.fderiv_right (by norm_num)).differentiableAt one_ne_zero

def partialAt (X : ChartMap) (v : Coordinates) (p : Coordinates) :=
  fderiv ℝ (Function.uncurry X) p v

theorem SmoothChart.sliceDiff (hx : SmoothChart X s θ) (v : Coordinates) :
    DifferentiableAt ℝ (partialAt X v) (s,θ) ∧
    ∀ w, fderiv ℝ (partialAt X v) (s,θ) w =
      fderiv ℝ (fderiv ℝ (Function.uncurry X)) (s,θ) w v := by
  have hv : HasFDerivAt (fun _ : Coordinates ↦ v)
      (0 : Coordinates →L[ℝ] Coordinates) (s,θ) := hasFDerivAt_const _ _
  have hh := hx.jet.hasFDerivAt.clm_apply hv
  refine ⟨hh.differentiableAt,?_⟩
  intro w
  unfold partialAt
  rw [hh.fderiv]
  simp

theorem SmoothChart.radial (hx : SmoothChart X s θ) :
    DifferentiableAt ℝ (Function.uncurry (OpticalWKB.radial X)) (s,θ) ∧
    ∀ w, fderiv ℝ (Function.uncurry (OpticalWKB.radial X)) (s,θ) w =
      fderiv ℝ (fderiv ℝ (Function.uncurry X)) (s,θ) w (1,0) := by
  have he : Function.uncurry (OpticalWKB.radial X) =ᶠ[𝓝 (s,θ)]
      partialAt X (1,0) := by
    filter_upwards [hx.1] with p hp
    exact (horizontal (H := X) (s := p.1) (θ := p.2) hp).deriv
  have hh := hx.sliceDiff (1,0)
  exact ⟨hh.1.congr_of_eventuallyEq he,fun w ↦ by rw [he.fderiv_eq]; exact hh.2 w⟩

theorem SmoothChart.angular (hx : SmoothChart X s θ) :
    DifferentiableAt ℝ (Function.uncurry (OpticalWKB.angular X)) (s,θ) ∧
    ∀ w, fderiv ℝ (Function.uncurry (OpticalWKB.angular X)) (s,θ) w =
      fderiv ℝ (fderiv ℝ (Function.uncurry X)) (s,θ) w (0,1) := by
  have he : Function.uncurry (OpticalWKB.angular X) =ᶠ[𝓝 (s,θ)]
      partialAt X (0,1) := by
    filter_upwards [hx.1] with p hp
    exact (vertical (H := X) (s := p.1) (θ := p.2) hp).deriv
  have hh := hx.sliceDiff (0,1)
  exact ⟨hh.1.congr_of_eventuallyEq he,fun w ↦ by rw [he.fderiv_eq]; exact hh.2 w⟩

theorem SmoothChart.interchange (hx : SmoothChart X s θ) :
    OpticalWKB.angular (OpticalWKB.radial X) s θ = OpticalWKB.radial (OpticalWKB.angular X) s θ := by
  have h₁ := (vertical (H := OpticalWKB.radial X) hx.radial.1).deriv
  have h₂ := (horizontal (H := OpticalWKB.angular X) hx.angular.1).deriv
  rw [hx.radial.2] at h₁
  rw [hx.angular.2] at h₂
  exact h₁.trans ((hx.2.isSymmSndFDerivAt (by simp) (0,1) (1,0)).trans h₂.symm)

#print axioms SmoothChart.jet
#print axioms SmoothChart.sliceDiff
#print axioms SmoothChart.radial
#print axioms SmoothChart.angular
#print axioms SmoothChart.interchange
end Helmholtz.Paper.WKB
end
