import CnSmoothGraph

/-!
Lemma 3.1, lines 582–590. Closure under addition and scalar multiplication
is on the compactly supported open-disk tests themselves. The previous
larger domain is used only for the already proved integral estimates.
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


variable {m : Medium} {φ ψ : Field} {u p v q : Space}

theorem here_zero : Here 7 0 := by
  refine ⟨contDiff_const,?_,?_⟩
  · change IsCompact (closure (Function.support (0:Field)))
    simp
  · simp [tsupport]

theorem here_add (h : Here 7 φ) (g : Here 7 ψ) : Here 7 (φ+ψ) := by
  have hs : tsupport (φ+ψ) ⊆ tsupport φ ∪ tsupport ψ := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x hx
    by_cases hz : φ x = 0
    · exact Or.inr (subset_tsupport ψ (fun hh ↦ hx (by simp [hz,hh])))
    · exact Or.inl (subset_tsupport φ hz)
  have hc : IsCompact (tsupport φ ∪ tsupport ψ) :=
    (show IsCompact (tsupport φ) from h.2.1).union g.2.1
  exact ⟨h.1.add g.1,hc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (union_subset h.2.2 g.2.2)⟩

theorem here_scale (h : Here 7 φ) (c : ℂ) : Here 7 (c • φ) := by
  have hs : tsupport (c • φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    exact subset_tsupport φ (fun hz ↦ hx (by simp [hz]))
  have hc : IsCompact (tsupport φ) := h.2.1
  exact ⟨contDiff_const.smul h.1,hc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans h.2.2⟩

theorem smooth_empty (hm : OriginalMedium m) : SmoothGraph m 0 0 := by
  have he : sampleOf here_zero = 0 := Subtype.ext rfl
  have hh := smooth_entry hm here_zero
  rwa [he,map_zero,map_zero] at hh

theorem SmoothGraph.add (h : SmoothGraph m u p) (g : SmoothGraph m v q)
    (hm : OriginalMedium m) : SmoothGraph m (u+v) (p+q) := by
  obtain ⟨φ,hφ,rfl,rfl⟩ := h.sample hm
  obtain ⟨ψ,hψ,rfl,rfl⟩ := g.sample hm
  have he : sampleOf (here_add hφ hψ) = sampleOf hφ+sampleOf hψ := Subtype.ext rfl
  have hh := smooth_entry hm (here_add hφ hψ)
  rwa [he,map_add,map_add] at hh

theorem SmoothGraph.scale (h : SmoothGraph m u p) (hm : OriginalMedium m)
    (c : ℂ) : SmoothGraph m (c • u) (c • p) := by
  obtain ⟨φ,hφ,rfl,rfl⟩ := h.sample hm
  have he : sampleOf (here_scale hφ c) = c • sampleOf hφ := Subtype.ext rfl
  have hh := smooth_entry hm (here_scale hφ c)
  rwa [he,map_smul,map_smul] at hh

#print axioms here_zero
#print axioms here_add
#print axioms here_scale
#print axioms smooth_empty
#print axioms SmoothGraph.add
#print axioms SmoothGraph.scale

end Helmholtz.WaveWindow.Control
end
