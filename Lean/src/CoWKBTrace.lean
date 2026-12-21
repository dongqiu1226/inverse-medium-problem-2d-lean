import CoWKBSections
import GeArcData

/-! Lemma 5.2, 1538–1540. Trace and interior scaling use the very same
local weak derivatives. The observing circle and the source parameter
use arclength. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single Helmholtz.Simple.ContinuousBand

def arcLength (b : ℝ) := 2*Real.pi*b

/-- Classical scaled trace and Sobolev bounds for arbitrary scalar fields
on a disk. The observation circle is strictly inside the disk. -/
def diskInequalities (l b P : ℝ) :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ u : Wave, Continuous u → ∀ D : ℝ,
    0 ≤ D → scaledH2 l h u D →
    squareBound (edgeMeasure (arcLength b)) (fun s ↦ u (boundaryPoint b s)) (P*D/Real.sqrt h) ∧
    squareBound (volume.restrict (ball (0:Plane) 1)) u D ∧
    ∀ z : Plane, ‖z‖ ≤ 1 → h*‖u z‖ ≤ P*D

theorem scale_trace {l b P k C : ℝ} {u : Wave}
    (hi : diskInequalities l b P) (hk : 1 ≤ k) (hc : 0 ≤ C) (hu : Continuous u)
    (hs : scaledH2 l (1/k) u (C/(k*Real.sqrt k))) :
    squareBound (edgeMeasure (arcLength b)) (fun s ↦ u (boundaryPoint b s)) (P*C/k) ∧
    squareBound (volume.restrict (ball (0:Plane) 1)) u (C/(k*Real.sqrt k)) ∧
    ∀ z : Plane, ‖z‖ ≤ 1 → ‖u z‖ ≤ P*C/Real.sqrt k := by
  have hk' : 0 < k := by linarith
  have hsq := Real.sqrt_pos.mpr hk'
  obtain ⟨ht,hb,hm⟩ := hi (1/k) (by positivity) (by rw [one_div]; exact inv_le_one_of_one_le₀ hk)
    u hu _ (by positivity) hs
  rw [one_div,Real.sqrt_inv,show P*(C/(k*Real.sqrt k))/(Real.sqrt k)⁻¹ =
    P*C/k by field_simp] at ht
  refine ⟨ht,hb,?_⟩
  intro z hz
  have he := hm z hz
  field_simp at he ⊢
  nlinarith

theorem arc_mass {b : ℝ} (hb : 0 < b) :
    (edgeMeasure (arcLength b) Set.univ).toReal = arcLength b := by
  have h : 0 < arcLength b := by unfold arcLength; positivity
  simp [edgeMeasure,Real.volume_Ioc,ENNReal.toReal_ofReal h.le]

#print axioms scale_trace
#print axioms arc_mass
end Helmholtz.Paper.WKB
end
