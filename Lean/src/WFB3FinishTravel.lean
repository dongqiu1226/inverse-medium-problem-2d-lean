import WFB3FinishBand
import HourESmall
import CloseOptical
import FinishB4Prior

/-! The optical upper bound for the sharpness witnesses survives
regularization of C⁴,¹ media. We first compare the two infima over
the same paths. This works even on the diagonal and requires no
measurable selection of minimizing rays. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open Set Filter MeasureTheory
open scoped Topology
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.Simple.OpticalVariation
open Helmholtz.Concentration.P1S5Geometry (arcDistance small_close linear_path
  linear_cost observedMeasure observedChords arc_integrable)
open Helmholtz.Concentration.Lines.Endpoint (circlePoint circlePoint_norm)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Interfaces.RayForms (boundary_finite)
open Helmholtz.P1ChordArea (Pair)
open Helmholtz.Simple.Upper (delta_bound)
set_option maxHeartbeats 1800000

variable {l : ℕ} {β e B k : ℝ} {a b : Medium} {x y : Plane}

theorem optical_range (hl : 2 ≤ l) (he : e ≤ 1/2)
    (ha : a ∈ smallClass l β e) (x : Plane) :
    1/2 ≤ Real.sqrt (a.n x) ∧ Real.sqrt (a.n x) ≤ 2 := by
  have hx : |a.n x - 1| ≤ e := ((small_close ha hl).1.2 x).1
  have h := Real.sq_sqrt (a.pos x).le
  have hr := Real.sqrt_nonneg (a.n x)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  constructor <;> nlinarith

theorem speed_comparison (hl : 2 ≤ l) (he : e ≤ 1/2)
    (ha : a ∈ smallClass l β e) (hb : b ∈ smallClass l β e) (x : Plane) :
    Real.sqrt (a.n x) ≤ (1+2*uniformError a b)*Real.sqrt (b.n x) := by
  have hx := (optical_range hl he ha x).1
  have hy := (optical_range hl he hb x).1
  have hu : 0 ≤ uniformError a b := norm_nonneg _
  have h : a.n x-b.n x ≤ uniformError a b := (le_abs_self _).trans (delta_bound a b x)
  have hp : Real.sqrt (a.n x)-Real.sqrt (b.n x) ≤ uniformError a b := by
    rcases le_total (Real.sqrt (a.n x)) (Real.sqrt (b.n x)) with hi|hi
    · exact (sub_nonpos.mpr hi).trans hu
    have hh := mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ Real.sqrt (a.n x)+Real.sqrt (b.n x)-1 by linarith)
    nlinarith only [hh,h,Real.sq_sqrt (a.pos x).le,Real.sq_sqrt (b.pos x).le]
  nlinarith [mul_le_mul_of_nonneg_left hy hu]

theorem distance_comparison (hl : 2 ≤ l) (he : e ≤ 1/2)
    (ha : a ∈ smallClass l β e) (hb : b ∈ smallClass l β e)
    (hx : x ∈ disk B) (hy : y ∈ disk B) :
    distance B x y a.n - distance B x y b.n ≤ 4 * uniformError a b * ‖y-x‖ := by
  have hu : 0 ≤ uniformError a b := norm_nonneg _
  have hu' : 0 < 1+2*uniformError a b := by positivity
  have h₁ : distance B x y a.n / (1+2*uniformError a b) ≤ distance B x y b.n := by
    refine le_csInf ⟨_,_,linear_path hx hy,rfl⟩ ?_
    rintro _ ⟨γ,hγ,rfl⟩
    rw [div_le_iff₀ hu',mul_comm]
    refine (competitor hγ a.n).trans ?_
    unfold length
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one (length_integrable hγ a.cont.continuousOn)
      ((length_integrable hγ b.cont.continuousOn).const_mul _)
    intro t _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (speed_comparison hl he ha hb _) (norm_nonneg _)
  have h₂ := (competitor (linear_path hx hy) b.n).trans
    (linear_cost hx hy (by norm_num : (0:ℝ) ≤ 2) (fun z _ => (optical_range hl he hb z).2))
  nlinarith only [(div_le_iff₀ hu').mp h₁,mul_le_mul_of_nonneg_left h₂ hu]

theorem arc_limit {u : ℕ → Medium} (hl : 2 ≤ l) (he : e ≤ 1/2) (hB : 0 < B)
    (ha : a ∈ smallClass l β e) (hu : ∀ i, u i ∈ smallClass l β e)
    (h : Tendsto (fun i => (u i).linf) atTop (𝓝 a.linf)) (q : Pair) :
    Tendsto (fun i => arcDistance B (u i) q) atTop (𝓝 (arcDistance B a q)) := by
  have hx (s : ℝ) : circlePoint B s ∈ disk B :=
    mem_closedBall_zero_iff.mpr (circlePoint_norm hB _).le
  have ht : Tendsto (fun i => 4 * uniformError (u i) a *
      ‖circlePoint B q.2-circlePoint B q.1‖) atTop (𝓝 0) := by
    simpa only [uniformError,sub_self,norm_zero,mul_zero,zero_mul] using
      (((h.sub_const a.linf).norm.const_mul 4).mul_const ‖circlePoint B q.2-circlePoint B q.1‖)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun i => norm_nonneg _) ?_ ht
  intro i
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  refine ⟨distance_comparison hl he (hu i) ha (hx _) (hx _),?_⟩
  have hw := distance_comparison hl he ha (hu i) (hx q.1) (hx q.2)
  rwa [show uniformError a (u i) = uniformError (u i) a from norm_sub_rev _ _] at hw

theorem clipped_limit {u v : ℕ → Medium} (hB : 0 < B) (hk : 0 ≤ k)
    (ha : ∀ q, Tendsto (fun i => arcDistance B (u i) q) atTop (𝓝 (arcDistance B a q)))
    (hb : ∀ q, Tendsto (fun i => arcDistance B (v i) q) atTop (𝓝 (arcDistance B b q))) :
    Tendsto (fun i => clippedEnergy (observedMeasure B) (arcDistance B) (u i) (v i) k) atTop
      (𝓝 (clippedEnergy (observedMeasure B) (arcDistance B) a b k)) := by
  letI : IsFiniteMeasure (boundaryMeasure B) := boundary_finite B
  letI : IsFiniteMeasure (observedMeasure B) := by unfold observedMeasure; infer_instance
  unfold clippedEnergy
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · filter_upwards with i
    exact (arc_integrable hB (u i) (v i) hk).integrableOn.aestronglyMeasurable
  · filter_upwards with i
    filter_upwards with q
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (le_min zero_le_one (mul_nonneg hk (abs_nonneg _))) (min_le_left _ _)
  · exact integrable_const _
  filter_upwards with q
  exact (tendsto_const_nhds.min (((ha q).sub (hb q)).abs.const_mul k)).pow 2

#print axioms clipped_limit
end Helmholtz.Simple.Diff.Regularization
end
