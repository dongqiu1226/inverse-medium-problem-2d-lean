import WaWeightMaps

/-! Lemma 3.1. The datum is only L² and harmonic on the open radius-seven
disk. Use the zero extension in L² without imposing a trace on the datum. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)
open Helmholtz.Direct.Comparison (Here LocalEquation OriginalMedium zeroTest L2Lift)
open Helmholtz.Concentration.LocalResolvent (lap)
open InnerProductSpace (toDual)

variable {H : Field} {m : Coef}

def dataSpace (h : MemLp H 2 (volume.restrict (ball 7))) : Ltwo :=
  ((memLp_indicator_iff_restrict
    (show MeasurableSet (ball 7) from Metric.isOpen_ball.measurableSet)).mpr h).toLp _

theorem data_ae (h : MemLp H 2 (volume.restrict (ball 7))) :
    ∀ᵐ x : Node, dataSpace h x = (ball 7).indicator H x :=
  MemLp.coeFn_toLp _

theorem data_norm (h : MemLp H 2 (volume.restrict (ball 7))) :
    ‖dataSpace h‖ = diskNorm 7 H := by
  have he : (fun x ↦ ‖dataSpace h x‖^2) =ᵐ[volume]
      (ball 7).indicator (fun x ↦ ‖H x‖^2) := by
    filter_upwards [data_ae h] with x hx
    by_cases hs : x ∈ ball 7
    · simp [hx,indicator_of_mem hs]
    · simp [hx,indicator_of_notMem hs]
  have hi := integral_congr_ae he
  rw [square_integral,integral_indicator (show MeasurableSet (ball 7) from Metric.isOpen_ball.measurableSet),← disk_square] at hi
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hi

theorem lap_vanish {φ : Field} (h : Here 7 φ) {x : Node} (hx : x ∉ ball 7) :
    lap φ x = 0 := by
  have hn : x ∉ tsupport φ := fun hs ↦ hx (h.2.2 hs)
  have he : φ =ᶠ[𝓝 x] fun _ ↦ (0:ℂ) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hn] with y hy
    by_contra hv
    exact hy (subset_closure (show y ∈ Function.support φ from hv))
  have hd : fderiv ℝ φ =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]
    simp
  unfold lap
  rw [hd.fderiv_eq]
  simp

theorem data_harmonic (h : MemLp H 2 (volume.restrict (ball 7)))
    (he : LocalEquation 7 1 0 H) {φ : Field} (hφ : Here 7 φ) :
    (∫ x, dataSpace h x*(-lap φ x)) = 0 := by
  have ht : (fun x ↦ dataSpace h x*(-lap φ x)) =ᵐ[volume]
      (fun x ↦ H x*(-lap φ x)) := by
    filter_upwards [data_ae h] with x hx
    by_cases hs : x ∈ ball 7
    · rw [hx,indicator_of_mem hs]
    · simp [lap_vanish hφ hs]
  rw [integral_congr_ae ht]
  simpa using (he φ hφ).2

#print axioms data_ae
#print axioms data_norm
#print axioms lap_vanish
#print axioms data_harmonic
end Helmholtz.WaveWindow.Control
end
