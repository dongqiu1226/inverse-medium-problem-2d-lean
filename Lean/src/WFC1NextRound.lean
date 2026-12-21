import WFC1NextHarmonic

/- Section 6.2, lines 2390–2413. The coefficient formula, retraction
of a cut-off wave and antipodal rule all refer to the same extension
by zero. In particular the antipodal rule is not a propagation input. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {μ : Measure Triple} {S : SphereChart (Waves μ)}
    {A : Op ℂ LocalOp} {M : Model ℂ} {D : Set ℂ} {«λ₀» : ℝ} {f : ℂ → Triple}

structure SpectralData (S : SphereChart (Waves μ)) where
  resolution : Resolution S
  measure : MeasurePreserving (fun z : Triple => -z) μ μ
  parity : ∀ u, ∀ᵐ z ∂μ, S.P u z = u (-z)
  scalar : ∀ j m, ∃ Y : Triple → ℂ, Harmonic j Y ∧
    ∀ v, resolution.coeff j m v = ∫ z, conj (Y z)*v z ∂μ

def coordinatesOn (d : SpectralData S) (p : Transfer μ M «λ₀» D f) :
    CoordinateSystem d.resolution M «λ₀» D f where
  lift := p.lift
  read := p.read
  restriction := p.recovery
  antipodal := fun τ _ => p.flip d.parity d.measure τ
  coefficients := by
    intro j m
    obtain ⟨Y,hY,hc⟩ := d.scalar j m
    exact ⟨_,p.harmonic hY,fun v hv => (hc _).trans (p.test_integral hY hv)⟩

/-- The remaining calculus concerns an arbitrary chart and a fixed
spectral model. It has no quantifier over a source wave or a choice
of extension and no existential choice of restriction. -/
def CalculusInCharts (A : Op ℂ LocalOp) (S : SphereChart (Waves μ)) :=
  ∀ {M : Model ℂ} {D : Set ℂ} {«λ₀» : ℝ} {f : ℂ → Triple},
    ∀ p : Transfer μ M «λ₀» D f, CalculusOn A S M «λ₀» D p.read

theorem round_theory (law : AreaFormula μ) (d : SpectralData S) (hc : CalculusInCharts A S) :
    RoundTheory A S := by
  refine ⟨d.resolution,?_⟩
  intro M bg «λ₀» D f hd hf
  obtain ⟨p⟩ := transfer law bg hd hf
  exact ⟨coordinatesOn d p,hc p⟩

theorem half_read (d : SpectralData S) (p : Transfer μ M «λ₀» D f)
    (τ : ℂ → ℂ) (u : Waves area) :
    ∀ᵐ x ∂area, coordinates x ∈ D → τ (coordinates x) ∈ D →
      f (τ (coordinates x)) = -f (coordinates x) →
        p.read (S.U π (p.lift u)) x = -Complex.I * extendDisk u (τ (coordinates x)) := by
  rw [spectral_half S.degrees,map_smul]
  filter_upwards [Lp.coeFn_smul (-Complex.I) (p.read (S.P (p.lift u))),
    p.flip d.parity d.measure τ u] with x hx hy hz ht hf
  rw [hx,Pi.smul_apply,smul_eq_mul,hy hz ht hf]
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
