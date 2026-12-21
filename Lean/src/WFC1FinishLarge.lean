import WFC1FinishMove
import WFC1FinishAtlas
import WFC1FinishWeyl

/-! The weak-solution high-frequency estimate follows from the
existing assumptions. All chart tests and both L² spaces retain their
original measure. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {A : Op ℂ LocalOp} {ν : Measure Triple} {S : SphereChart (Waves ν)}
    {lee : LeeFlow (Phase ℂ)}

theorem weak_large (zero : ZeroEstimate A) (loc : Localization A) (ps : Pseudolocal A)
    (reg : InteriorRegularity) (green : GreenTesting) (W : WeylLocal A)
    (inf : OffWindow.InfinityPrinciple A) : WeakLargeMomentum := by
  intro M bg t ht ha hz u g hu hg he G ho hd hr τ hτ U hU hm v hv z hx h4
  apply tight_pull hτ hU hx h4 hv
  exact physical_tight zero loc ps reg green W inf bg ht ha hz ho hd
    ⟨hu,g,hg,hr,he⟩ (hm hx)

theorem complete_round (zero : ZeroEstimate A) (pairing : UncutPairing A)
    (pr : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (reg : InteriorRegularity) (green : GreenTesting) (sr : OffWindow.StandardRules A)
    (law : AreaFormula ν) (d : SpectralData S) (standard : StandardChart S) :
    WeylLocal A ∧ RoundTheory A S := by
  have W := weyl_local zero pairing pr loc ps sr
  have large := weak_large zero loc ps reg green W sr.infinity
  exact ⟨W,round_calculus law d loc large standard⟩

#print axioms weak_large
#print axioms complete_round
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
