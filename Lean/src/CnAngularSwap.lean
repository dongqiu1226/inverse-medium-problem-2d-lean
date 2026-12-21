import CnAngularIntegration

/-!
An angular Bochner integral can be interchanged with a compactly supported
integrable spatial multiplier, including the free Green singularity.
The normalization is dθ/(2π). The product is bilinear, with no conjugation.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent


variable {U : TotalField} {a : Field} {R : ℝ}

theorem multiplier_joint (hc : Continuous (Function.uncurry U))
    (hR : 0 ≤ R) (ha : Integrable a) (hs : ∀ y, R < ‖y‖ → a y = 0) (g : CircleL2) :
    Integrable (fun p : Plane × ℝ ↦ a p.1*(U p.1 p.2*g p.2)) (volume.prod ν) := by
  letI := finite_arc
  have hi := ha.mul_prod (density_integrable g)
  obtain ⟨M,hM,hm⟩ := field_cap hc hR
  have hi' : Integrable (fun p : Plane × ℝ ↦ a p.1*g p.2) (volume.prod ν) := hi
  have he : (fun p : Plane × ℝ ↦ a p.1*(U p.1 p.2*g p.2)) =
      fun p ↦ U p.1 p.2*(a p.1*g p.2) := by
    funext p
    ring
  rw [he]
  apply (hi'.norm.const_mul M).mono'
    (hc.aestronglyMeasurable.mul hi'.aestronglyMeasurable)
  filter_upwards [plane_angle_ae] with p hp
  change ‖U p.1 p.2*(a p.1*g p.2)‖ ≤ _
  rw [norm_mul]
  rcases le_or_gt ‖p.1‖ R with hx|hx
  · exact mul_le_mul_of_nonneg_right (hm _ hx _ hp) (norm_nonneg (a p.1*g p.2))
  · simp [hs _ hx]

theorem multiplier_swap (hc : Continuous (Function.uncurry U)) (hR : 0 ≤ R)
    (ha : Integrable a) (hs : ∀ y, R < ‖y‖ → a y = 0) (g : CircleL2) :
    (∫ x, a x*synthesisValue U g x) =
      averageTurn (fun θ ↦ ∫ x, a x*U x θ) g := by
  letI := finite_arc
  have hh := multiplier_joint hc hR ha hs g
  have he := (integral_prod _ hh).symm.trans (integral_prod_symm _ hh)
  have h₀ (y : Plane) :
      (∫ θ, a y*(U y θ*g θ) ∂ν) = a y*(∫ θ, U y θ*g θ ∂ν) := integral_const_mul _ _
  have h₁ (θ : ℝ) : (∫ y, a y*(U y θ*g θ)) = (∫ y, a y*U y θ)*g θ := by
    simp_rw [← mul_assoc]
    rw [integral_mul_const]
  simp only [h₀,h₁] at he
  unfold synthesisValue averageTurn
  simp_rw [← mul_div_assoc]
  rw [integral_div,he]

theorem averageTurn_mul (f : Slice) (g : CircleL2) (z : ℂ) :
    averageTurn (fun θ ↦ z*f θ) g = z*averageTurn f g := by
  simp only [averageTurn,mul_assoc,integral_const_mul,mul_div_assoc]

theorem averageTurn_sub {f h : Slice} (hf : Continuous f) (hh : Continuous h) (g : CircleL2) :
    averageTurn (f-h) g = averageTurn f g-averageTurn h g := by
  simp only [averageTurn,Pi.sub_apply,sub_mul]
  rw [integral_sub (continuous_times_density hf g) (continuous_times_density hh g),sub_div]

#print axioms multiplier_joint
#print axioms multiplier_swap
#print axioms averageTurn_mul
#print axioms averageTurn_sub

end Helmholtz.Direct.Comparison
end
