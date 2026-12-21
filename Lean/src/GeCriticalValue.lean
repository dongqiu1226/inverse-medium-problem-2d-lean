import GeRayPull

/-!
Appendix B.2, lines 2951–2964. Classification C.
Full original first clause. One common smallness threshold for all
distinct endpoints, including arbitrarily short chords.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

theorem simple_stationary {J : ℕ} {μ : MetricJet} {Φ : PhaseJet} {z z' : Plane}
    {h : ℝ} {x p : Trajectory} {g : Multiplier}
    (hr : RayFamily (J+2) (scaledMetric μ J h) z z' x p g)
    (hh : 0 < h) (hm : MetricSmooth J μ) (hf : PhaseSmooth J Φ)
    (hb : base_phase Φ) (he : Eikonal μ Φ J) (hz : z ∈ K) (hz' : z' ∈ K)
    (hne : z ≠ z') (θ : ℝ) (hθ : ‖z'-z‖ • direction θ = z'-z) :
    ContDiffAt ℝ J (diskDistance μ J z z') 0 ∧
      ∃ a : ℕ → ℂ, (∀ j ≤ J, substituted Φ J z z' θ a 1 j = 0) ∧
        ∀ j ≤ J, substituted Φ J z z' θ a 0 j =
          (distanceCoeff (diskDistance μ J z z') j : ℂ) := by
  have h₀ : ∀ᶠ u in 𝓝 (0:ℝ), pullParam x h 0 u = z :=
    (pull_open h).mono (fun _ hu ↦ (hr.2.2.2.1 _ hu).1)
  have h₁ : ∀ᶠ u in 𝓝 (0:ℝ), pullParam x h 1 u = z' :=
    (pull_open h).mono (fun _ hu ↦ (hr.2.2.2.1 _ hu).2)
  exact real_critical hm hf hb he hz hz' hne hθ h₀ h₁ (pull_inside hr)
    (pull_regular hr.1 h) (pull_regular hr.2.1 h) (pull_regular hr.2.2.1 h)
    (pull_laws hr hh hm) (pull_energy hr hh) (pull_speed hr hh)

/-- The only external input is ordinary simple geodesic dependence.
No lower bound on the chord is needed for the stationary identity. -/
theorem stationary_all (bSimple : SimpleEndpoint)
    {J : ℕ} {m : ℝ} {μ : ℝ → MetricJet} {Φ : ℝ → PhaseJet}
    (hi : TravelInput J m μ Φ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀, ∀ z ∈ K, ∀ z' ∈ K, z ≠ z' →
      ∀ θ : ℝ, ‖z'-z‖ • direction θ = z'-z →
        ContDiffAt ℝ J (diskDistance (μ h) J z z') 0 ∧
          ∃ a : ℕ → ℂ, (∀ j ≤ J, substituted (Φ h) J z z' θ a 1 j = 0) ∧
            ∀ j ≤ J, substituted (Φ h) J z z' θ a 0 j =
              (distanceCoeff (diskDistance (μ h) J z z') j : ℂ) := by
  obtain ⟨_,hm,C,h₀,hC,hh₀,H⟩ := input_data hi
  obtain ⟨η,hη,_,Hη⟩ := uniform_endpoints bSimple hC hm J
  refine ⟨min h₀ η,lt_min hh₀ hη,?_⟩
  intro h hh z hz z' hz' hne θ hθ
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hh.2
  obtain ⟨hc,hf,hb,he,hd⟩ := H h ⟨hh.1,hu⟩
  obtain ⟨x,p,g,hr⟩ := (Hη h ⟨hh.1,hv⟩ _ hc hd).2 z hz z' hz' hne
  exact simple_stationary hr hh.1 hc hf hb he hz hz' hne θ hθ

#print axioms simple_stationary
#print axioms stationary_all
end Helmholtz.Concentration.BTwo.Ge
end
