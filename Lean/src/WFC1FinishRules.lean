import WFC1FinishContinuity

/-! The ordinary left calculus is independent of the real-frequency
index set. The remaining Weyl estimates involve arbitrary smooth
symbols and weak solutions. They contain no lens, translation,
directional separation hypothesis or cancellation. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
variable {A : Op ℂ LocalOp}

structure DiskEstimates (A : Op ℂ LocalOp) : Prop where
  left : OrdinaryLeft
  locality : LeftLocal A
  unit : UnitCutoff A
  infinity : InfinityPrinciple A
  regular : CutRegular A
  weyl : WeylSupport A

theorem DiskEstimates.standard (E : DiskEstimates A) (loc : Localization A) :
    StandardRules A :=
  ⟨E.unit,E.infinity,E.regular,global_laws E.left.continuity E.left E.locality loc,E.weyl⟩

#print axioms DiskEstimates.standard
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
