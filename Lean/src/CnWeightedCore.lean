import CnTestDomain

/-!
Lemma 3.1, low frequency. The established weighted Poincaré bound
uses one coordinate and a diameter of 14. The same gap works at zero
and for every medium with the stated common upper bound.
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


variable {m : Medium} {u p v q : Space} {B : ℝ}

def spatialGap (B : ℝ) := (1+(spatialLength B)^2)⁻¹

theorem spatialGap_pos (B : ℝ) : 0 < spatialGap B := by
  unfold spatialGap
  positivity

theorem real_green (hm : OriginalMedium m) (f g : Sample) :
    inner ℝ (value hm.1.continuous f) (operator hm.1.continuous hm.2.1 g) =
      inner ℝ (gradient f) (gradient g) := by
  rw [real_inner_comm,SpatialGraph.real_part,green hm.1.continuous hm.2.1,
    ← SpatialGraph.real_part,real_inner_comm]

theorem SmoothGraph.symmetric (h : SmoothGraph m u p) (g : SmoothGraph m v q)
    (hm : OriginalMedium m) : inner ℝ u q = inner ℝ v p := by
  obtain ⟨_,_,rfl,rfl⟩ := h.sample hm
  obtain ⟨_,_,rfl,rfl⟩ := g.sample hm
  rw [real_green hm,real_green hm,real_inner_comm]

theorem SmoothGraph.energy_gap (h : SmoothGraph m u p)
    (hm : OriginalMedium m) (hb : ∀ x, m x ≤ B) :
    spatialGap B * ‖u‖^2 ≤ inner ℝ u p := by
  obtain ⟨φ,hφ,rfl,rfl⟩ := h.sample hm
  let f := sampleOf hφ
  have hh := pow_le_pow_left₀ (norm_nonneg _)
    (poincare hm.1.continuous hm.2.1 hb f) 2
  rw [mul_pow] at hh
  rw [real_green hm,real_inner_self_eq_norm_sq,spatialGap,
    inv_mul_le_iff₀ (by positivity : 0 < 1+(spatialLength B)^2)]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (sq_nonneg _))

theorem symmetric_core (hm : OriginalMedium m) (hb : ∀ x, m x ≤ B) :
    SymmetricCore (SmoothGraph m) (spatialGap B) where
  pos := spatialGap_pos _
  add := fun h g ↦ h.add g hm
  scale := fun c {_ _} h ↦ h.scale hm c
  empty := smooth_empty hm
  symmetry := fun h g ↦ h.symmetric g hm
  gap := fun h ↦ h.energy_gap hm hb

#print axioms spatialGap_pos
#print axioms real_green
#print axioms SmoothGraph.symmetric
#print axioms SmoothGraph.energy_gap
#print axioms symmetric_core

end Helmholtz.WaveWindow.Control
end
