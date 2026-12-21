import FinishB3HankelEnergy
import FinishB3HankelRough
import NextD1Simple

/-! Third derivatives in the annular estimates follow from the
already-used two undifferentiated terms and the two radial identities.
The outgoing profile is the one used in the Green representation. -/
noncomputable section
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB (TwoOrders)
open Filter Set
open scoped ContDiff Topology
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

namespace Helmholtz.Simple.Upper.Defect.Shell

open Orders

theorem symbol_of_two_orders {H : Profile} (h : Relations H) (hh : TwoOrders H) :
    HankelSymbol H := by
  obtain ⟨hx,hy,hx₁,hy₁,hx₂,hy₂⟩ := sharp_two h hh
  obtain ⟨hr,hs,hf⟩ := rough_three h hh
  obtain ⟨hx₃,hy₃⟩ := (law₃ h).sharpen hr hs hf
  have hall (ν j : ℕ) (hn : ν ≤ 1) (hj : j ≤ 3) :
      Rate j (iteratedDeriv j (raw H ν)) := by
    interval_cases ν <;> interval_cases j
    · exact hx
    · exact hx₁
    · exact hx₂
    · exact hx₃
    · exact hy
    · exact hy₁
    · exact hy₂
    exact hy₃
  let I := Fin 2 × Fin 4
  have hrates (p : I) : Rate p.2.val (iteratedDeriv p.2.val (raw H p.1.val)) :=
    hall _ _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)
  unfold Rate at hrates
  choose C hC he using hrates
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0:ℝ)).and (eventually_all.mpr he))
  refine ⟨max 1 B,T,zero_lt_one.trans_le (le_max_left _ _),(hT T le_rfl).1,?_⟩
  intro ν hn j hj t ht
  obtain ⟨hp,ha⟩ := hT t ht
  let p : I := (⟨ν,by omega⟩,⟨j,by omega⟩)
  constructor
  · have hv := Orders.regular h hj hp
    interval_cases ν
    · exact hv.1
    exact hv.2
  have hu : C p ≤ max 1 B := (show C p ≤ B from hB ⟨p,rfl⟩).trans (le_max_right _ _)
  exact (ha p).trans (div_le_div_of_nonneg_right hu (by positivity))

#print axioms symbol_of_two_orders
end Helmholtz.Simple.Upper.Defect.Shell

namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.HourD (ClassicalFacts)
open Boundary Defect Defect.Cone

/-- The remaining input is independent of the Hankel profile. -/
structure OpticalSources : Prop where
  fresnel : FiniteMorse.RealArc.FresnelLimit
  disk : DiskFacts
  sign : JacobiSignFormula
  polar : PolarJacobiFormula
  santalo : SantaloIdentity

theorem OpticalSources.formulas (h : OpticalSources) {H : Profile}
    (c : ClassicalFacts H) (hh : TwoOrders H) : OpticalFormulas H :=
  ⟨⟨h.fresnel,Shell.symbol_of_two_orders c.relations hh,h.disk⟩,h.sign,h.polar,h.santalo⟩

#print axioms OpticalSources.formulas
end Helmholtz.Simple.Upper.Incoming
end
