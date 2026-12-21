import GeMotionFlat

/-!
Appendix B.2, lines 2951–2988. Classification C.
A real C^{J+1} normalized Hamilton flow on the segment implies both
parts of the critical-value identity. No complex family of rays or
angular analytic continuation is assumed.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {μ : MetricJet} {J : ℕ} {Φ : PhaseJet} {z z' : Plane} {θ : ℝ}
  {x p : Trajectory} {g : Multiplier}

def energyLaw (μ : MetricJet) (J : ℕ) (x p : Trajectory) : Prop :=
  ∀ t ∈ seg, ∀ᶠ u in 𝓝 (0:ℝ), ‖p t u‖^2 = metricValue μ J (x t u) u

theorem smooth_distance (h₀ : ∀ᶠ u in 𝓝 (0:ℝ), x 0 u = z)
    (hg : localSmooth J g) (hs : speedLaw μ J z z' x g) :
    NearC (J+1) (diskDistance μ J z z') 0 := by
  have ht : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
  have hv : ContDiff ℝ (J+1 : ℕ) (metricValue μ J z) := by
    unfold metricValue
    fun_prop
  have h : NearC (J+1) (fun u ↦ g 0 u * metricValue μ J z u) 0 := by
    filter_upwards [hg.sample_at ht] with u hu
    exact hu.mul hv.contDiffAt
  apply h.congr
  filter_upwards [hs 0 ht,h₀] with u hu hzu
  exact (hzu ▸ hu : g 0 u * metricValue μ J z u = diskDistance μ J z z' u).symm

theorem real_critical (hm : MetricSmooth J μ) (hf : PhaseSmooth J Φ)
    (hb : base_phase Φ) (he : Eikonal μ Φ J)
    (hz : z ∈ K) (hz' : z' ∈ K) (hne : z ≠ z')
    (hθ : ‖z'-z‖ • direction θ = z'-z)
    (h₀ : ∀ᶠ u in 𝓝 (0:ℝ), x 0 u = z) (h₁ : ∀ᶠ u in 𝓝 (0:ℝ), x 1 u = z')
    (hi : positionInside x) (hx : localSmooth J x) (hp : localSmooth J p)
    (hg : localSmooth J g) (hl : localLaws J μ x p g) (hen : energyLaw μ J x p)
    (hs : speedLaw μ J z z' x g) :
    ContDiffAt ℝ J (diskDistance μ J z z') 0 ∧
      ∃ a : ℕ → ℂ, (∀ j ≤ J, substituted Φ J z z' θ a 1 j = 0) ∧
        ∀ j ≤ J, substituted Φ J z z' θ a 0 j =
          (distanceCoeff (diskDistance μ J z z') j : ℂ) := by
  have hd := (smooth_distance h₀ hg hs).mono (show J ≤ J+1 by omega)
  have hs₀ := flat_initial hm hb he hz hz' hne hθ hi hx hp hl
    h₀.self_of_nhds h₁.self_of_nhds hs
  have ht : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
  refine ⟨hd.at_point,ray_critical (v := momentumC p) (g := factorC g)
    hb he (differential_data hm hf) hz h₀ h₁ (fun _ h ↦ hx.inside_at hi h)
    hd.real_line (phase_input hf (K_sub_U hz) θ) (phase_input hf (K_sub_U hz') θ)
    ?_ ?_ (fun _ h ↦ factor_regular hg (inside h))
    (fun _ h ↦ momentum_regular hp h)
    (fun _ hj ↦ coefficient_regular hx hi hm ht hj)
    (fun _ h l _ hj ↦ force_regular hx hi hm (inside h) l hj)
    (fun _ h ↦ gradient_regular hx hi hf h θ)
    (fun _ h ↦ turn_regular hx hi hf (inside h) θ)
    (fun _ h ↦ hessian_regular hx hi hf (inside h) θ)
    ?_ ?_ (force_trace hx hi hp hl)
    (fun _ hj ↦ phase_trace hx hi hf hl hj θ)
    (fun _ hj ↦ angle_trace hx hi hf hl hj θ)
    (fun l _ hj ↦ gradient_trace hx hi hf hl hj θ l)⟩
  · simp [momentumC,hs₀,direction,ca]
  · simp [momentumC,hs₀,direction,sa]
  · intro t ht
    filter_upwards [hen t ht] with u hu
    rw [kinetic_cast,metric_cast,hu]
  · intro t ht
    filter_upwards [hs t (inside ht)] with u hu
    rw [factorC,metric_cast,← Complex.ofReal_mul,hu]

#print axioms smooth_distance
#print axioms real_critical
end Helmholtz.Concentration.BTwo.Ge
end
