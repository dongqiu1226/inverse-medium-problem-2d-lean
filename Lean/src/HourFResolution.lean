import HourFHarmonics

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Common external model. The coordinate statement is for every
smooth round chart, and the calculus rules are universally quantified
over ordinary microlocal cutoffs. Earlier internal structures are
constructed from these inputs below. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : SphereChart E} {A : Op ℂ LocalOp}

def RoundTheory (A : Op ℂ LocalOp) (S : SphereChart E) : Prop :=
  ∃ R : Resolution S,
    ∀ (M : Model ℂ), M.Background → ∀ («λ₀» : ℝ) (D : Set ℂ) (f : ℂ → Triple),
      D ⊆ Metric.closedBall (0:ℂ) 2 → IsRound M «λ₀» D f →
      ∃ c : CoordinateSystem R M «λ₀» D f, CalculusOn A S M «λ₀» D c.read

theorem RoundTheory.prepare (rt : RoundTheory A S) : PreparedRound A S := by
  obtain ⟨R,hr⟩ := rt
  intro M bg «λ₀» D f hd hf
  obtain ⟨c,hc⟩ := hr M bg «λ₀» D f hd hf
  let L := c.atlas bg hf.positive
  exact ⟨L,assemble_cutoffs (L:=L) R.multipliers hf.positive hc⟩

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
