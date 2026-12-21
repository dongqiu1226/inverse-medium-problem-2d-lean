import GeSampling

/-!
Appendix B.2, lines 2951–2987. Classification C.
The metric, phase and endpoints are precisely the objects of the
paper. A real ray together with ordinary mixed time derivatives
suffices for the full stationary identity at every order J. The next
step is to derive the time traces from the real Hamilton equations.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

theorem ray_critical {J : ℕ} {θ : ℝ} {Φ : PhaseJet} {μ : MetricJet} {z z' : Plane}
    {x : Trajectory} {g : ℝ → ℝ → ℂ} {v : ℝ → Momentum}
    (hb : base_phase Φ) (he : Eikonal μ Φ J) (hd : DifferentialData J μ Φ)
    (hz : z ∈ K) (h₀ : ∀ᶠ u in 𝓝 (0:ℝ), x 0 u = z)
    (h₁ : ∀ᶠ u in 𝓝 (0:ℝ), x 1 u = z')
    (hx : ∀ t ∈ seg, Inside (x t))
    (hdist : RealRegular J (diskDistance μ J z z'))
    (hzθ : ∀ i ≤ J, SmoothAt (J+1) (Φ i z) θ)
    (hzθ' : ∀ i ≤ J, SmoothAt (J+1) (Φ i z') θ)
    (hv₀ : v 0 0 0 = ca θ) (hv₁ : v 0 1 0 = sa θ)
    (hg : ∀ t ∈ interiorTime, SmoothAt J (g t) 0)
    (hv : ∀ t ∈ seg, ∀ l, SmoothAt J (v t l) 0)
    (hm : ∀ i ≤ J, SmoothAt J (sampleM μ (x 0) i) 0)
    (hforceReg : ∀ t ∈ interiorTime, ∀ l, ∀ i ≤ J, SmoothAt J (sampleB μ (x t) l i) 0)
    (hG : ∀ t ∈ seg, regularV J θ (sampleG Φ (x t)))
    (hZ : ∀ t ∈ interiorTime, regularV J θ (sampleT Φ (x t)))
    (hH : ∀ t ∈ interiorTime, ∀ l, regularV J θ (sampleH Φ (x t) l))
    (hkin : ∀ t ∈ seg, kinetic (v t) =ᶠ[𝓝 (0:ℝ)] polynomialReal J (sampleM μ (x t)))
    (hspd : ∀ t ∈ interiorTime, (fun u => g t u * polynomialReal J (sampleM μ (x t)) u)
      =ᶠ[𝓝 (0:ℝ)] (fun u => (diskDistance μ J z z' u:ℂ)))
    (hforce : ∀ l, SingleTrace J (fun t => v t l)
      (fun t u => g t u * polynomialReal J (sampleB μ (x t) l) u))
    (hphase : ∀ i ≤ J, TableTrace J θ (fun t => sample Φ (x t) i)
      (fun t => along (g t) (v t) (sampleG Φ (x t)) i))
    (hangle : ∀ i ≤ J, TableTrace J θ (fun t => sampleA Φ (x t) i)
      (fun t => along (g t) (v t) (sampleT Φ (x t)) i))
    (hgradient : ∀ l, ∀ i ≤ J, TableTrace J θ (fun t => sampleG Φ (x t) l i)
      (fun t => along (g t) (v t) (sampleH Φ (x t) l) i)) :
    ∃ a : ℕ → ℂ, (∀ j ≤ J, substituted Φ J z z' θ a 1 j = 0) ∧
      ∀ j ≤ J, substituted Φ J z z' θ a 0 j =
        (distanceCoeff (diskDistance μ J z z') j : ℂ) := by
  obtain ⟨hf₀,ha₀,hw⟩ := sample_fixed h₀ θ J Φ
  obtain ⟨hf₁,ha₁,_⟩ := sample_fixed h₁ θ J Φ
  obtain ⟨hc,hs⟩ := source_wave hb (K_sub_U hz)
  have ht₀ : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
  exact critical_transport (F := fun t => sample Φ (x t)) (A := fun t => sampleA Φ (x t))
    (G := fun t => sampleG Φ (x t)) (Z := fun t => sampleT Φ (x t))
    (H := fun t => sampleH Φ (x t)) (m := fun t => sampleM μ (x t))
    (b := fun t => sampleB μ (x t)) (g := g) (v := v)
    hdist hzθ hzθ' hf₀ hf₁ ha₀ ha₁ hw hc hs hv₀ hv₁ hg hv hm hforceReg hG hZ hH
    (fun t ht => sample_flat hb (hx t (inside ht)) θ) hkin hspd
    (sampled_square he (hx 0 ht₀) θ)
    (fun t ht => sampled_space he hd (hx t (inside ht)) θ)
    (fun t ht => sampled_turn he hd (hx t (inside ht)) θ)
    hforce hphase hangle hgradient

#print axioms ray_critical
end Helmholtz.Concentration.BTwo.Ge
end
