import WFC1FinishCapture

/-! main.tex, Section 6.2, lines 2393–2423. All operators are
quantized in a common chart on the sphere. Neither the physical
Weyl operator nor the lens parameters occur in the chart rules below.
No output estimate for a patch or for a fixed propagation time occurs
in the assumptions. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {S : SphereChart (Waves ν)} {A : Op ℂ LocalOp}

/-- [Z], Chapters 4, 8, 11, 12 and 14. All occurrences of support,
core, restriction and quantization refer to the same operator class. -/
def StandardChart (S : SphereChart (Waves ν)) :=
  ∀ {M : Model ℂ} {D : Set ℂ} {«λ₀» : ℝ} {f : ℂ → Triple},
    ∀ p : Transfer ν M «λ₀» D f, ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) →
      StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
    ∃ Ψ : MicrolocalClass (Waves ν), ChartSymbols M D k Ψ ∧
      FunctionalSymbol S M «λ₀» k Ψ ∧ EllipticInverse S «λ₀» k Ψ ∧
      RightCut p k Ψ ∧ OutputCut p k Ψ ∧ SupportProducts S k Ψ ∧
      Conjugation S M «λ₀» D Ψ

theorem chart_rules (d : SpectralData S) (loc : Localization A) (large : WeakLargeMomentum)
    (standard : StandardChart S) : ChartRules A S := by
  intro M D «λ₀» f p k hk ha hz
  obtain ⟨Ψ,a,funct,ell,r,o,prod,eg⟩ := standard p k hk ha hz
  have ht (n) : 0 < scale k n := inv_pos.mpr (zero_lt_one.trans_le (hk n))
  exact ⟨Ψ,a,funct,locality p ht a r,capture_on_chart p loc large ht ha hz a o,ell,
    off_relation d.resolution a funct prod eg⟩

theorem round_calculus (areaLaw : AreaFormula ν) (d : SpectralData S)
    (loc : Localization A) (large : WeakLargeMomentum) (standard : StandardChart S) :
    RoundTheory A S :=
  round_theory areaLaw d (ChartRules.calculus (chart_rules d loc large standard) d)

#print axioms chart_rules
#print axioms round_calculus
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
