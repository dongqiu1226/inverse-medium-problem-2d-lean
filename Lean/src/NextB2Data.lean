import NextB2Commute
import Helmholtz.P1S5Half

/-! Closed disk support controls the pointwise singular part of the
commutator. Both estimates use the same representative of the negative
Sobolev norm, including the power of 2π in the inhomogeneous weight. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1RayFourier
open Helmholtz.P1S5Symbol (Symbol realLift density density_cont density_nonneg density_energy)
open MeasureTheory Filter Metric FourierTransform
open scoped Real
set_option maxHeartbeats 1300000

def spectrum (v : Contrast) : SpectrumE := 𝓕 (realLift v : Plane → ℂ)

theorem spec_cont {v : Contrast} (hv : Supported v) : Continuous (spectrum v) :=
  VectorFourier.fourierIntegral_continuous (L:=innerₗ Plane)
    Real.continuous_fourierChar continuous_inner (unit_integrable (complex_supported hv))

theorem spec_mass {v : Contrast} (hv : Supported v) :
    MassE (spectrum v) negativeE (negativeHalf v) := by
  apply (negative_iff (spec_cont hv).measurable).mp
  have he : rootMass negativeE (spectrum v) = density (realLift v : Plane → ℂ) := by
    funext x
    rw [rootMass,negativeE,Real.sqrt_inv,density,div_eq_mul_inv,mul_comm]
    rfl
  rw [he]
  exact ⟨density_nonneg _,(density_cont (unit_integrable
    (complex_supported hv))).measurable,(density_energy hv).1,Real.sqrt_nonneg _,
    (density_energy hv).2.symm.le⟩

theorem disk_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Contrast, Supported v →
      ∀ᵐ ξ ∂volume, ‖ξ‖ ≤ 2 → ‖spectrum v ξ‖ ≤ B * negativeHalf v := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) 2).exists_bound_of_continuousOn
    packet_continuous.continuousOn
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro v hv
  have he : freq v =ᵐ[volume] spectrum v :=
    integral_rep (realLift v) (unit_integrable (complex_supported hv))
  filter_upwards [window_test (complex_supported hv),he] with ξ hξ hq
  intro h
  rw [← hq,← half_norm]
  change ‖(𝓕 (Complex.ofRealCLM.compLp v : State) : State) ξ‖ ≤ _
  rw [hξ]
  change ‖inner ℂ ((𝓕 (window ξ)).toLp 2) (freq v)‖ ≤ _
  rw [← probe_pairing]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((hB ξ (by simpa [mem_closedBall] using h)).trans (le_abs_self _)) (norm_nonneg _))

theorem errorFactor_pos {D M : ℝ} (hd : 0 ≤ D) (hm : 0 ≤ M) :
    0 < errorFactor D M := by
  have hc := (kernel_bounds hd).1.pos
  have hi := local_total.pos
  unfold errorFactor
  positivity

theorem supported_gain {D : ℝ} (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Contrast, Supported v → ∀ p, Symbol p D →
      MassE (bracket p (spectrum v)) positiveE (C*negativeHalf v) := by
  obtain ⟨M,hm,h⟩ := disk_bound
  exact ⟨_,errorFactor_pos hd hm,fun v hv _ hp =>
    bracket_gain hp hd (spec_mass hv) hm (h v hv)⟩

theorem weighted_gain {D : ℝ} (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ v q : Contrast, Supported v → Supported q →
      ∀ p σ, Symbol p D → Symbol σ D →
      (∀ᵐ x ∂(volume : Measure Plane), (q x : ℂ) = (v x : ℂ)*σ x) →
      MassE (bracket p (spectrum q)) positiveE (C*negativeHalf v) := by
  obtain ⟨C,hc,h⟩ := supported_gain hd
  refine ⟨C * P1S5Symbol.cost D,mul_pos hc (P1S5Symbol.cost_pos hd),?_⟩
  intro v q hv hq p σ hp hσ he
  have hh := h q hq p hp
  apply (positive_iff hh.meas).mp
  refine ((positive_iff hh.meas).mpr hh).enlarge ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (P1S5Symbol.half_product hq hv hd hσ he) hc.le

end Helmholtz.Simple.Upper.HalfOrder
end
