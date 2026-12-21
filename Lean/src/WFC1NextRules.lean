import WFC1NextParametrix

/-! The six ordinary calculus rules use a single symbolic class.
Scale, chart, region and spectral model are all fixed before the
project-specific choice of sectors and time windows. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {S : SphereChart (Waves ν)} {A : Op ℂ LocalOp}

def ChartRules (A : Op ℂ LocalOp) (S : SphereChart (Waves ν)) :=
  ∀ {M : Model ℂ} {D : Set ℂ} {«λ₀» : ℝ} {f : ℂ → Triple},
  ∀ p : Transfer ν M «λ₀» D f, ∀ k : ℕ → ℝ, (∀ m, 1 ≤ k m) →
    StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
    ∃ Ψ : MicrolocalClass (Waves ν), ChartSymbols M D k Ψ ∧
      FunctionalSymbol S M «λ₀» k Ψ ∧ LocalityLaw D k p.read Ψ ∧
      LocalizationLaw A M D k p.read Ψ ∧ EllipticInverse S «λ₀» k Ψ ∧
      OffRelation S M «λ₀» k Ψ

theorem ChartRules.calculus (laws : ChartRules A S) (d : SpectralData S) :
    CalculusInCharts A S := by
  intro M D «λ₀» f p k hk ha hz
  obtain ⟨Ψ,a,b,c,r,i,g⟩ := laws p k hk ha hz
  exact ⟨Ψ,a.cut,functional p.bg b,c,r,elliptic a i,egorov d.resolution p.bg p.round.positive g⟩

#print axioms ChartRules.calculus
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
