import Helmholtz.P1S4PhysicalBox

/-! Lemma 4.7, C. Output support without an external indicator.
The input row of the first leg forces the spatial cutoff. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol Helmholtz.P1S4Rows
open Helmholtz.P1Path Helmholtz.P1S4Reference Helmholtz.P1S4RawProp
namespace Helmholtz.P1S4Actual

variable {Z B : Set Phase} {Φ : Flow} {T R l d r h : ℝ}

theorem PhysicalBox.term_zero (K : PhysicalBox Z B Φ T R l d r)
    (hh : 0 < h) {x : Plane} (hx : x ∉ closedBall 0 (R+d))
    (t : Times) (α : ℂ) (q v : Plane → ℂ) : K.term h x t α q v = 0 := by
  have he (ξ) : K.first.c x ξ = 0 := by
    by_contra hb
    have hc := K.first.start (x,ξ) (subset_tsupport (Function.uncurry K.first.c) hb)
    rw [dist_comm,Prod.dist_eq] at hc
    exact hx ((K.support ∅ 0 x ((le_max_left _ _).trans hc)).resolve_left (notMem_empty _))
  have hr : fixedRow K.first.c h x = 0 := by
    obtain ⟨_,_,ht⟩ := budget K.first.incoming.smooth K.first.incoming.compact
    rw [fixed_row ht hh]
    exact packet_zero ht hh he
  have hs (z) : side K.first.W h (-(t 0)) x z = 0 := by
    simp [side,PhysicalLeg.W,physical,P1S4Embed.kernel,hr]
  simp [term,P1S4Integral.term,hs]

#print axioms PhysicalBox.term_zero
end Helmholtz.P1S4Actual
end
