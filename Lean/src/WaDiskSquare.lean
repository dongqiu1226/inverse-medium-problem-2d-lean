import WaGreen

/-! Lemma 2.2. Conversion between local mass and the actual whole-space L²
norm. Forcing need only be square integrable, and is never evaluated at a
point independently of its almost-everywhere class. -/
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
open Helmholtz.WaveWindow.FirstWave.CommonDisk (local_mem)

theorem square_integral {μ : Measure Node} (w : Lp ℂ 2 μ) :
    (∫ x, ‖w x‖^2 ∂μ) = ‖w‖^2 := by
  rw [← real_inner_self_eq_norm_sq w,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem disk_square (R : ℝ) (u : Field) :
    (diskNorm R u)^2 = ∫ x in ball R, ‖u x‖^2 := by
  exact Real.sq_sqrt (integral_nonneg (fun x ↦ sq_nonneg _))

theorem disk_mem (R : ℝ) {u : Field} (hu : Continuous u) :
    MemLp u 2 (volume.restrict (ball R)) :=
  (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mp (local_mem hu R)

theorem bounded_source {f : Ltwo} {F : Field}
    (hf : MemLp F 2 volume) (he : ∀ᵐ x : Node, ‖F x‖ ≤ ‖f x‖) (R : ℝ) :
    diskNorm R F ≤ ‖f‖ := by
  have hi : Integrable (fun x ↦ ‖F x‖^2) volume := hf.norm.integrable_sq
  have hi' : Integrable (fun x ↦ ‖f x‖^2) volume := (Lp.memLp f).norm.integrable_sq
  have h₁ : (∫ x in ball R, ‖F x‖^2) ≤ ∫ x, ‖F x‖^2 :=
    setIntegral_le_integral hi (ae_of_all _ (fun x ↦ sq_nonneg _))
  have h₂ : (∫ x, ‖F x‖^2) ≤ ∫ x, ‖f x‖^2 :=
    integral_mono_ae hi hi' (he.mono fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have h := h₁.trans h₂
  rw [square_integral f,← disk_square] at h
  nlinarith [norm_nonneg f]

theorem bounded_observation {u : Field} {w : Ltwo} {S R : ℝ}
    (hu : Continuous u) (hr : S < R)
    (he : ∀ᵐ x : Node, ‖w x‖ ≤ ‖(ball S).indicator u x‖) :
    ‖w‖ ≤ diskNorm R u := by
  rw [disk_extension R hu]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he,ball_ae R u hu] with x hx hx'
  rw [hx']
  refine hx.trans ?_
  by_cases hs : x ∈ ball S
  · have ht := mem_ball.mpr ((mem_ball.mp hs).trans hr)
    rw [indicator_of_mem hs,indicator_of_mem ht]
  · rw [indicator_of_notMem hs,norm_zero]
    exact norm_nonneg _

#print axioms square_integral
#print axioms disk_square
#print axioms disk_mem
#print axioms bounded_source
#print axioms bounded_observation
end Helmholtz.WaveWindow.Control
end
