import CnIncidentVariation

/-!
Joint continuity for the precise incident and outgoing data of the paper.
This theorem derives the regularity needed for the product arclength norm
from a compact-source estimate with unrestricted dependence on n and k.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


variable {F : Forward} {n : Medium} {k : ℝ} {u : TotalField}

theorem Physical.continuous_scattered (h : Physical F n k u)
    (hn : Continuous n) (hf : ∀ x, 1 < ‖x‖ → n x = 1) (hc : LocalSource n k) :
    Continuous (fun p : Plane × ℝ ↦ scatter k u p.2 p.1) := by
  rw [Metric.continuous_iff]
  rintro ⟨x,α⟩ ε he
  obtain ⟨δ,hδ,hd⟩ := h.angle_uniform hn hf hc α
    (show 0 < ‖x‖+1 by positivity) (half_pos he)
  obtain ⟨η,hη,hs⟩ := (Metric.continuous_iff.mp (h.smooth α).continuous) x (ε/2) (half_pos he)
  refine ⟨min (min δ η) 1,lt_min (lt_min hδ hη) zero_lt_one,?_⟩
  rintro ⟨y,β⟩ hy
  rw [Prod.dist_eq] at hy
  have hy' := lt_min_iff.mp hy
  have hβ : dist β α < δ := (le_max_right _ _).trans_lt
    (hy'.1.trans_le (min_le_left _ _))
  have hx : dist y x < η := (le_max_left _ _).trans_lt
    (hy'.1.trans_le (min_le_right _ _))
  have hb : ‖y‖ ≤ ‖x‖+1 := by
    have h₁ := (le_max_left _ _).trans_lt hy'.2
    rw [dist_eq_norm] at h₁
    linarith [norm_sub_norm_le y x]
  apply (dist_triangle _ (scatter k u α y) _).trans_lt
  exact (add_lt_add_of_le_of_lt (hd β hβ y hb) (hs y hx)).trans_eq (add_halves ε)

theorem Physical.observes (h : Physical F n k u)
    (hn : Continuous n) (hf : ∀ x, 1 < ‖x‖ → n x = 1) (hc : LocalSource n k) :
    Observes F n k u := by
  refine ⟨?_,h⟩
  have ht := (h.continuous_scattered hn hf hc).add (incident_joint k)
  have he : (fun p : Plane × ℝ => scatter k u p.2 p.1) + (fun p => inc k p.2 p.1) = Function.uncurry u := by
    funext p
    simp [scatter, Function.uncurry]
  rw [← he]
  exact ht

#print axioms Physical.continuous_scattered
#print axioms Physical.observes

end Helmholtz.Direct.Comparison
end
