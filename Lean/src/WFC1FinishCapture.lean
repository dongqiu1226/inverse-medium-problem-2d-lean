import WFC1FinishMass
import WFC1FinishLocality
import WFC1FinishLocal

/-! Finite-frequency pseudolocality and large-frequency ellipticity
are used separately. In particular the wavefront set of a weak L²
solution is not assumed to determine its norm. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {«λ₀» : ℝ} {f : ℂ → Triple}
    {D K : Set ℂ} {t k : ℕ → ℝ} {Ψ : MicrolocalClass (Waves ν)} {A : Op ℂ LocalOp}

/-- [Z], Chapters 8 and 12, L² elliptic estimate at fibre infinity.
The weak equation is in the physical disk and the test may be written
in any rigid Euclidean coordinates on an open subset. The forcing is
assumed small only in L² on compact subsets of the testing region. -/
def WeakLargeMomentum :=
  ∀ (M : Model ℂ), M.Background →
    ∀ t : ℕ → ℝ, (∀ n, 0 < t n) → StrictAnti t → Tendsto t atTop (𝓝 0) →
    ∀ (u g : ℕ → Waves area), Moderate t u → Moderate t g →
    (∀ n, Weak insertTest (freeDifferential (t n)) (baseOp area coordinates M) (u n) (g n)) →
    ∀ G : Set ℂ, IsOpen G → G ⊆ Metric.ball (0:ℂ) 4 → RapidOn G t g →
    ∀ (τ : ℂ → ℂ), Isometry τ → ∀ U, IsOpen U → MapsTo τ U G →
    ∀ v : ℕ → Waves area, (∀ n, ∀ᵐ x ∂area, coordinates x ∈ U →
      v n x = extendDisk (u n) (τ (coordinates x))) →
    ∀ z ∈ U, ‖z‖ < 4 → TightAt t v z

/-- [Z], Chapters 4 and 8. Compact phase support of an operator
bounds its output frequencies locally. The second rule is the usual
inclusion WF((I-Q)w) ⊆ WF(w) ∩ WF'(I-Q), at finite frequencies,
written in terms of Fourier samples in the same chart. -/
structure OutputCut (p : Transfer ν M «λ₀» D f) (k : ℕ → ℝ)
    (Ψ : MicrolocalClass (Waves ν)) : Prop where
  compact : ∀ Q, Ψ.admissible Q → ∀ w : ℕ → Waves ν, Moderate (scale k) w →
    ∀ z ∈ D, TightAt (scale k) (fun n => p.read (Q n (w n))) z
  complement : ∀ Q, Ψ.admissible Q → ∀ w : ℕ → Waves ν, Moderate (scale k) w →
    ∀ x : PhasePt, x.1 ∈ D →
      (silent (scale k) (fun n => p.read (w n)) x ∨ x ∈ Ψ.core Q) →
        silent (scale k) (fun n => p.read (w n) - p.read (Q n (w n))) x

theorem tight_solution {v : ℕ → Waves area} (bg : M.Background)
    (large : WeakLargeMomentum) (ht : ∀ n, 0 < t n) (ha : StrictAnti t)
    (hz : Tendsto t atTop (𝓝 0)) (hs : LocalSolution M K t v) :
    ∀ z ∈ K, ‖z‖ < 4 → TightAt t v z := by
  obtain ⟨u,τ,G,U,hm,hG,hd,⟨hu,g,hg,hg',he⟩,ho,hk,hτ,hv⟩ := hs
  exact fun z h => large M bg t ht ha hz u g hu hg he G hG hd hg' τ hm U ho hτ v hv z (hk h)

set_option maxHeartbeats 1600000 in
theorem capture_on_chart (p : Transfer ν M «λ₀» D f) (loc : Localization A)
    (large : WeakLargeMomentum) (ht : ∀ n, 0 < scale k n) (ha : StrictAnti (scale k))
    (hz : Tendsto (scale k) atTop (𝓝 0)) (a : ChartSymbols M D k Ψ)
    (o : OutputCut p k Ψ) : LocalizationLaw A M D k p.read Ψ := by
  intro K hc hd Q hQ w hw hs hwf
  let u := fun n => p.read (w n)
  let v := fun n => p.read (Q n (w n))
  have hu : Moderate (scale k) u := mod_apply ht p.read hw
  have hv : Moderate (scale k) v :=
    mod_apply ht p.read (mod_product ht (a.bounded _ hQ) hw (fun n => (Q n).le_opNorm _))
  have hr := eventual_sub ht hz hu hv
  have h : Captured (scale k) (fun n => u n-v n) K := by
    apply capture_compact hc
    intro z hz'
    have h4 : ‖z‖ < 4 := by
      have h2 := p.small (hd hz')
      rw [Metric.mem_closedBall,dist_zero_right] at h2
      linarith
    have h₁ := tight_solution p.bg large ht ha hz hs z hz' h4
    have h₂ := o.compact Q hQ w hw z (hd hz')
    refine TightAt.quiet ht ha hz loc hr h4 (TightAt.sub ht h₁ h₂) ?_
    intro ξ
    apply (loc _ ht ha hz _ hr _ h4).mpr
    apply o.complement Q hQ w hw (z,ξ) (hd hz')
    by_cases hmem : (z,ξ) ∈ WF A (scale k) u
    · exact Or.inr (hwf _ hmem hz')
    exact Or.inl ((loc _ ht ha hz _ hu _ h4).mp hmem)
  simpa only [Captured,u,v,map_sub] using h

#print axioms capture_on_chart
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
