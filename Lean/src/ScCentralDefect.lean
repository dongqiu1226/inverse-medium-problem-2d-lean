import ScFilterBump

/-!
Lemma 4.7, line 1143. Compute the uniform quadratic
central difference of q directly from the signed mollifier.
No assumption on q differentiable twice is needed.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {n : Plane → ℝ} {D : ℝ} {μ : Measure Plane} [IsProbabilityMeasure μ]

theorem central_commute (n : Plane → ℝ) (x d z : Plane) :
    central (fun y ↦ central n y z) x d = central (fun y ↦ central n y d) x z := by
  have h₁ : x+d+z = x+z+d := by abel
  have h₂ : x+d-z = x-z+d := by abel
  have h₃ : x-d+z = x+z-d := by abel
  have h₄ : x-d-z = x-z-d := by abel
  unfold central
  dsimp only
  rw [h₁,h₂,h₃,h₄]
  ring

theorem translated_center (hn : Coefficient n D) (x d z : Plane) :
    |central (fun y ↦ central n y z) x d - central n x z| ≤ D*‖d‖^2 := by
  rw [central_commute]
  obtain ⟨hl,hu⟩ := abs_le.mp (central_error hn (x+z) d)
  obtain ⟨hl',hu'⟩ := abs_le.mp (central_error hn (x-z) d)
  change |(central n (x+z) d + central n (x-z) d)/2 - (n (x+z)+n (x-z))/2| ≤ _
  apply abs_le.mpr
  constructor <;> linarith

theorem stencil_center (hn : Coefficient n D) (x d z : Plane) :
    |central (fun y ↦ stencil n y z) x d - stencil n x z| ≤ 2*D*‖d‖^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (translated_center hn x d z)
  obtain ⟨hl',hu'⟩ := abs_le.mp (translated_center hn x d ((1/2:ℝ) • z))
  have hp := mul_nonneg hn.cp.le (sq_nonneg ‖d‖)
  unfold stencil
  unfold central at hl hu hl' hu' ⊢
  apply abs_le.mpr
  constructor <;> linarith

def smoothDefect (μ : Measure Plane) (r : ℝ) (n : Plane → ℝ) (x : Plane) :=
  mollify μ r n x - n x

theorem smooth_center (hn : Coefficient n D) (he : ∀ x, 1 < ‖x‖ → n x = 1)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (r : ℝ) (x d : Plane) :
    |central (smoothDefect μ r n) x d - smoothDefect μ r n x| ≤ 3*D*‖d‖^2 := by
  let g := fun x y : Plane ↦ stencil n x (r • y)
  have h (x : Plane) : Integrable (g x) μ :=
    stencil_integrable (flat_coefficient_data hn he) _ _
  let E := fun y ↦ (g (x+d) y+g (x-d) y)/2 - g x y
  have hi : Integrable E μ := (((h (x+d)).add (h (x-d))).div_const _).sub (h x)
  have hu : |∫ y, E y ∂μ| ≤ 2*D*‖d‖^2 := by
    have hb : ∀ y, ‖E y‖ ≤ 2*D*‖d‖^2 := by
      intro y
      rw [Real.norm_eq_abs]
      exact stencil_center hn x d (r • y)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm E).trans ?_
    exact (integral_mono hi.norm (integrable_const _) hb).trans_eq (by simp)
  unfold E at hu
  have hsum := integral_sub (((h (x+d)).add (h (x-d))).div_const (2:ℝ)) (h x)
  simp only [Pi.add_apply] at hsum
  rw [hsum,
    integral_div,integral_add (h (x+d)) (h (x-d))] at hu
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  obtain ⟨h₃,h₄⟩ := abs_le.mp (central_error hn x d)
  unfold central at h₃ h₄ ⊢
  unfold smoothDefect mollify
  unfold g at h₁ h₂
  apply abs_le.mpr
  constructor <;> linarith

#print axioms central_commute
#print axioms translated_center
#print axioms stencil_center
#print axioms smooth_center

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
