import CnTwoIncidences

/-!
The negative of an observation direction is represented on the original
turn by exchanging its two half-turns. No periodicity of the incident
representative, or of an arbitrary L² angular density, is needed.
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

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)


def opposite (θ : ℝ) := if θ ≤ π then θ+π else θ-π

theorem opposite_meas : Measurable opposite := by
  unfold opposite
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_id.add measurable_const) (measurable_id.sub measurable_const)

theorem opposite_projection (θ : ℝ) (x : Plane) :
    projection (opposite θ) x = -projection θ x := by
  unfold opposite projection
  split_ifs <;>
    simp [Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub] <;> ring

theorem opposite_integrable {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun β ↦ f (opposite β)) ν := by
  have hπ := Real.pi_pos
  obtain ⟨p,_,hp⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).exists_isMaxOn
    ⟨0,le_rfl,by positivity⟩ hf.norm.continuousOn
  letI := finite_arc
  apply (integrable_const (μ := ν) ‖f p‖).mono'
    (hf.measurable.comp opposite_meas).aestronglyMeasurable
  filter_upwards [angle_ae] with β hβ
  apply hp
  simp only [opposite,mem_Icc]
  split_ifs <;> constructor <;> linarith [hβ.1,hβ.2]

theorem opposite_integral {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ β, f (opposite β) ∂ν) = ∫ β, f β ∂ν := by
  have hπ := Real.pi_pos
  have h₁ : (∫ β in Ioc (0:ℝ) π, f (opposite β)) = ∫ β in π..2*π, f β := by
    have he : (∫ β in Ioc (0:ℝ) π, f (opposite β)) =
        (∫ β in Ioc (0:ℝ) π, f (β+π)) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro β hβ
      simp only [opposite,if_pos hβ.2]
    rw [he,← intervalIntegral.integral_of_le hπ.le,intervalIntegral.integral_comp_add_right]
    rw [zero_add,two_mul]
  have h₂ : (∫ β in Ioc π (2*π), f (opposite β)) = ∫ β in (0:ℝ)..π, f β := by
    have he : (∫ β in Ioc π (2*π), f (opposite β)) =
        (∫ β in Ioc π (2*π), f (β+(-π))) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro β hβ
      simp only [opposite,if_neg hβ.1.not_ge,sub_eq_add_neg]
    rw [he,← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_right,add_neg_cancel,
      show 2*π + -π = π by ring]
  have hi : IntegrableOn (fun β ↦ f (opposite β)) (Ioc 0 (2*π)) := opposite_integrable hf
  have hdis : Disjoint (Ioc (0:ℝ) π) (Ioc π (2*π)) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ hy.1.not_ge hx.2
  have hu : Ioc (0:ℝ) (2*π) = Ioc 0 π ∪ Ioc π (2*π) :=
    (Ioc_union_Ioc_eq_Ioc hπ.le (by linarith)).symm
  rw [hu] at hi
  unfold ν
  rw [hu,setIntegral_union hdis measurableSet_Ioc (hi.mono_set subset_union_left)
    (hi.mono_set subset_union_right),h₁,h₂,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _),← hu,intervalIntegral.integral_of_le (by positivity)]

#print axioms opposite_meas
#print axioms opposite_projection
#print axioms opposite_integrable
#print axioms opposite_integral

end Helmholtz.Direct.Comparison
end
