import GeVariationEnvelope

/-!
Appendix B.2, lines 2989–3000. Classification C.
The elementary comparison for the same length infimum bounds the
optical distance above and below. The speed bound does not require
a separation hypothesis.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {J : ℕ} {μ : MetricJet} {x p : Trajectory} {g : Multiplier}
  {z z' : Plane} {h t s : ℝ}

theorem travel_pinched (hm : MetricSmooth J μ)
    (hf : NearFlat (1/2) (scaledMetric μ J h)) (hs : s ∈ Window)
    (hz : z ∈ K) (hz' : z' ∈ K) (hne : z ≠ z') :
    ‖z'-z‖/2 ≤ travel (scaledMetric μ J h) z z' s ∧
    travel (scaledMetric μ J h) z z' s ≤ 1 := by
  obtain ⟨θ,hθ⟩ := chord_angle hne
  have hc : finite_metric μ J :=
    fun i hi ↦ (hm i hi).continuousOn.mono K_sub_U
  have hd := distance_near_flat hc hz hz' (direction_unit θ) hθ
    (u := s/h) (δ := 1/2) (fun _ hy ↦ hf.control hs (K_sub_U hy))
  have hL : ‖z'-z‖ ≤ 2/3 := by
    have hz₀ : ‖z‖ ≤ 1/3 := by simpa [K,Metric.mem_closedBall] using hz
    have hz₁ : ‖z'‖ ≤ 1/3 := by simpa [K,Metric.mem_closedBall] using hz'
    linarith [norm_sub_le z' z]
  change ‖z'-z‖/2 ≤ diskDistance μ J z z' (s/h) ∧ diskDistance μ J z z' (s/h) ≤ 1
  obtain ⟨h₀,h₁⟩ := abs_le.mp hd
  constructor <;> linarith

theorem energy_identity {M : MetricFamily} (hr : RayFamily (J+2) M z z' x p g)
    (ht : t ∈ seg) (hs : s ∈ Window) :
    M (x t s) s * speedSq (velocityRay p g t s) = (travel M z z' s)^2 := by
  obtain ⟨_,hp,hg⟩ := hr.2.2.2.2.1 t ht s hs
  rw [velocity_sq,velocityRay,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hp,← hg]
  ring

theorem bounded_speed (hr : RayFamily (J+2) (scaledMetric μ J h) z z' x p g)
    (hm : MetricSmooth J μ) (hf : NearFlat (1/2) (scaledMetric μ J h))
    (hz : z ∈ K) (hz' : z' ∈ K) (hne : z ≠ z') (ht : t ∈ seg)
    (hs : s ∈ Window) (l : Fin 2) : |velocityRay p g t s l| ≤ 2 := by
  have he := energy_identity hr ht hs
  have hx := K_sub_U (hr.2.2.2.2.1 t ht s hs).1
  have hl := (hf.pinched le_rfl hs hx).1
  obtain ⟨hd,hD⟩ := travel_pinched hm hf hs hz hz' hne
  have hd₀ := (show 0 ≤ ‖z'-z‖/2 by positivity).trans hd
  have hu := pow_le_pow_left₀ hd₀ hD 2
  have hv : speedSq (velocityRay p g t s) ≤ 2 := by
    have h₀ : 0 ≤ speedSq (velocityRay p g t s) := by rw [velocity_sq]; positivity
    nlinarith [mul_le_mul_of_nonneg_right hl h₀]
  unfold speedSq at hv
  have h₀ := sq_nonneg (velocityRay p g t s 0)
  have h₁ := sq_nonneg (velocityRay p g t s 1)
  have hb : (velocityRay p g t s l)^2 ≤ 2 := by
    fin_cases l
    · change (velocityRay p g t s 0)^2 ≤ 2
      linarith
    · change (velocityRay p g t s 1)^2 ≤ 2
      linarith
  rw [abs_le]
  constructor <;> nlinarith

#print axioms travel_pinched
#print axioms energy_identity
#print axioms bounded_speed
end Helmholtz.Concentration.BTwo.Ge
end
