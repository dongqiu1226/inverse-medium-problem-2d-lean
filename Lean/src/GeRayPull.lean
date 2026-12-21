import GeMetricWindow

/-!
Appendix B.2, lines 2958–2965. Classification C.
Pull the real simple geodesic back by s = h λ. This is where the
apparently inverse parameter scale s/h is canceled. All endpoint,
energy and differential equations use the original metric now.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def pullParam {E : Type*} (f : ℝ → ℝ → E) (h : ℝ) :=
  fun t u : ℝ ↦ f t (h*u)

variable {J : ℕ} {μ : MetricJet} {z z' : Plane} {h t : ℝ}
  {x p : Trajectory} {g : Multiplier}

theorem pull_open (h : ℝ) : ∀ᶠ u in 𝓝 (0:ℝ), h*u ∈ Window := by
  have hc : Continuous (fun u : ℝ ↦ h*u) := continuous_const.mul continuous_id
  exact hc.continuousAt.eventually
    (isOpen_Ioo.eventually_mem (by simpa using window_zero : h*0 ∈ Window))

theorem pull_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : RayC (J+2) f) (h : ℝ) :
    localSmooth J (pullParam f h) := by
  intro t ht
  have hc : ContDiff ℝ (J+1 : ℕ) (fun y : Time ↦ (y.1,h*y.2)) := by fun_prop
  have h₁ : h*0 ∈ Window := by simpa using window_zero
  exact ((hf t ht _ h₁).mono (show J+1 ≤ J+2 by omega)).comp
    (f := fun y : Time => (y.1,h*y.2)) (NearC.of_contDiff hc (t,0))

theorem pull_metric (μ : MetricJet) (J : ℕ) (hh : 0 < h) (u : ℝ) :
    familyAt (scaledMetric μ J h) (h*u) = (fun y ↦ metricValue μ J y u) := by
  funext y
  unfold familyAt scaledMetric
  rw [mul_div_cancel_left₀ _ hh.ne']

theorem pull_distance (μ : MetricJet) (J : ℕ) (hh : 0 < h)
    (z z' : Plane) (u : ℝ) :
    travel (scaledMetric μ J h) z z' (h*u) = diskDistance μ J z z' u := by
  rw [travel,pull_metric μ J hh,distance_eq]

theorem pull_inside (hr : RayFamily (J+2) (scaledMetric μ J h) z z' x p g) :
    positionInside (pullParam x h) := by
  intro t ht
  have h₁ : h*0 ∈ Window := by simpa using window_zero
  exact K_sub_U (hr.2.2.2.2.1 t ht _ h₁).1

theorem pull_speed (hr : RayFamily (J+2) (scaledMetric μ J h) z z' x p g)
    (hh : 0 < h) :
    speedLaw μ J z z' (pullParam x h) (pullParam g h) := by
  intro t ht
  filter_upwards [pull_open h] with u hu
  have a := (hr.2.2.2.2.1 t ht _ hu).2.2
  rw [pull_distance μ J hh] at a
  unfold scaledMetric at a
  rw [mul_div_cancel_left₀ _ hh.ne'] at a
  exact a

theorem pull_energy (hr : RayFamily (J+2) (scaledMetric μ J h) z z' x p g)
    (hh : 0 < h) :
    energyLaw μ J (pullParam x h) (pullParam p h) := by
  intro t ht
  filter_upwards [pull_open h] with u hu
  have a := (hr.2.2.2.2.1 t ht _ hu).2.1
  unfold scaledMetric at a
  rw [mul_div_cancel_left₀ _ hh.ne'] at a
  exact a

theorem pull_laws (hr : RayFamily (J+2) (scaledMetric μ J h) z z' x p g)
    (hh : 0 < h) (hm : MetricSmooth J μ) :
    localLaws J μ (pullParam x h) (pullParam p h) (pullParam g h) := by
  intro t ht
  have h₁ : ContinuousAt (@Prod.fst ℝ ℝ) (t,(0:ℝ)) := continuous_fst.continuousAt
  have h₂ : ContinuousAt (@Prod.snd ℝ ℝ) (t,(0:ℝ)) := continuous_snd.continuousAt
  filter_upwards [h₁.eventually (isOpen_Ioo.eventually_mem ht),h₂.eventually (pull_open h)]
    with y hy hu
  obtain ⟨hp,hd⟩ := hr.2.2.2.2.2 _ hy _ hu
  have hx := K_sub_U (hr.2.2.2.2.1 _ (inside hy) _ hu).1
  refine ⟨hp,?_⟩
  intro l
  have hv := hd l
  rw [pull_metric μ J hh,canonical_force hm hx] at hv
  exact hv

#print axioms pull_open
#print axioms pull_regular
#print axioms pull_metric
#print axioms pull_distance
#print axioms pull_inside
#print axioms pull_speed
#print axioms pull_energy
#print axioms pull_laws
end Helmholtz.Concentration.BTwo.Ge
end
