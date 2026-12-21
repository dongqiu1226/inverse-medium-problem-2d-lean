import WaAllFrequencies
import CnLocalGraph
import CnHarmonicChoice

/-!
Lemma 3.1, lines 582–590. Restrict the original weighted spatial graph
to smooth tests compactly supported in B₇. The coefficient does not need
second derivatives. Both directions identify precisely the L² equivalence
classes used for the Hilbert-space evolution.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.Concentration (basisVec)
open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent
open Helmholtz.WaveWindow.FirstWave
open Helmholtz.WaveWindow.FirstWave.PlanarTests
  (Sample Test Regular axis dir d₀ d₁ negLap valField opField value operator value_ae op_ae
    gradient green spatialLength length_nonneg poincare source source_mem value_square_upper
    space_mass source_square_upper disk_integrable line_deriv integral_direction_zero)
namespace Helmholtz.WaveWindow.Control


def SmoothGraph (m : Medium) : Relation Space := fun u p ↦
  ∃ φ : Field, Here 7 φ ∧
    (∀ᵐ x : Plane, u x = (Real.sqrt (m x):ℂ)*φ x) ∧
    (∀ᵐ x : Plane, p x = (Real.sqrt (m x):ℂ)⁻¹ * (-lap φ x))

variable {m : Medium} {φ : Field} {u p : Space}

theorem smooth_regular (h : Here 7 φ) (i : Fin 2) : Regular (axis i) φ := by
  rw [← basis_identification]
  exact ⟨h.1.differentiable (by simp),(dx_smooth i h.1).differentiable (by simp),
    (dx_smooth i (dx_smooth i h.1)).continuous,
    fun _ hx ↦ (vanishing_test h hx).1⟩

def sampleOf (h : Here 7 φ) : Sample :=
  ⟨φ,show Test φ from ⟨smooth_regular h 0,smooth_regular h 1⟩⟩

theorem sample_lap (h : Here 7 φ) (x : Plane) :
    negLap (sampleOf h).val x = -lap φ x := by
  rw [lap_dx h.1]
  change -(dir (axis 0) (dir (axis 0) φ) x + dir (axis 1) (dir (axis 1) φ) x) = _
  rw [← basis_identification,← basis_identification]
  rfl

theorem smooth_entry (hm : OriginalMedium m) (hφ : Here 7 φ) :
    SmoothGraph m (value hm.1.continuous (sampleOf hφ))
      (operator hm.1.continuous hm.2.1 (sampleOf hφ)) := by
  exact ⟨φ,hφ,value_ae hm.1.continuous (sampleOf hφ),by
    filter_upwards [op_ae hm.1.continuous hm.2.1 (sampleOf hφ)] with x hx
    rw [hx,opField,sample_lap]⟩

theorem smooth_graph (hm : OriginalMedium m) (hφ : Here 7 φ) :
    ∃ u p : Space, (∀ᵐ x : Plane, u x = (Real.sqrt (m x):ℂ)*φ x) ∧
      (∀ᵐ x : Plane, p x = (Real.sqrt (m x):ℂ)⁻¹ * (-lap φ x)) ∧ SmoothGraph m u p := by
  refine ⟨value hm.1.continuous (sampleOf hφ),operator hm.1.continuous hm.2.1 (sampleOf hφ),
    value_ae hm.1.continuous (sampleOf hφ),?_,smooth_entry hm hφ⟩
  filter_upwards [op_ae hm.1.continuous hm.2.1 (sampleOf hφ)] with x hx
  rw [hx,opField,sample_lap]

theorem SmoothGraph.sample (h : SmoothGraph m u p) (hm : OriginalMedium m) :
    ∃ φ : Field, ∃ hφ : Here 7 φ,
      u = value hm.1.continuous (sampleOf hφ) ∧
      p = operator hm.1.continuous hm.2.1 (sampleOf hφ) := by
  obtain ⟨φ,hφ,hu,hp⟩ := h
  refine ⟨φ,hφ,?_,?_⟩
  · apply Lp.ext
    filter_upwards [hu,value_ae hm.1.continuous (sampleOf hφ)] with x hx hy using hx.trans hy.symm
  apply Lp.ext
  filter_upwards [hp,op_ae hm.1.continuous hm.2.1 (sampleOf hφ)] with x hx hy
  rw [hx,hy,opField,sample_lap]

#print axioms smooth_regular
#print axioms sample_lap
#print axioms smooth_entry
#print axioms smooth_graph
#print axioms SmoothGraph.sample

end Helmholtz.WaveWindow.Control
end
