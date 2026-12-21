import ContinuousBand
import WFB3ArcContinuity

/- Lines 2066–2080. The exterior cancellation is built into the
   restriction of the trace comparison to observed chords. -/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Data Helmholtz.Simple.OpticalVariation MeasureTheory
open Helmholtz.P1ChordArea (Pair)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Simple (clippedEnergy)
open Helmholtz.Simple.PhaseLift (wave wave_norm wave_add clipped)
open Helmholtz.P1S5Flow (twoSize)

def observedMeasure (B : ℝ) := (boundaryMeasure B).restrict (observedChords B)
def tracePart (B k : ℝ) (u : Helmholtz.Data.Medium) (a : Pair → ℂ) (x : Pair) :=
  a x * wave (k * arcDistance B u x)

theorem phase_pair {k : ℝ} (hk : 0 < k) (u v : ℝ) (a b : ℂ) :
    ‖a * wave (k*u) - b * wave (k*v)‖ ≤
      ‖a-b‖ + ‖a‖ * (2 * clipped k (u-v)) := by
  have he : a * wave (k*u) - b * wave (k*v) =
      ((a-b) + a * (wave (k*(u-v))-1)) * wave (k*v) := by
    rw [show k*u = k*(u-v)+k*v by ring,wave_add]
    ring
  rw [he,norm_mul,wave_norm,mul_one]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (Helmholtz.Simple.ContinuousBand.phase_clip hk le_rfl (u-v)) (norm_nonneg _)

def traceMass (B k : ℝ) (u v : Helmholtz.Data.Medium) (a b : Pair → ℂ) :=
  ∫ x, ‖tracePart B k u a x - tracePart B k v b x‖^2 ∂observedMeasure B

theorem trace_bound {B k C M : ℝ} {u v : Helmholtz.Data.Medium} {a b : Pair → ℂ}
    (hB : 0 < B) (hk : 0 < k) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (ha : ∀ᵐ x ∂observedMeasure B, ‖a x‖ ≤ C)
    (hi : Integrable (fun x => ‖a x - b x‖^2) (observedMeasure B))
    (hd : (∫ x, ‖a x - b x‖^2 ∂observedMeasure B) ≤ (C*M)^2) :
    Real.sqrt (traceMass B k u v a b) ≤ 3*C*
      (Real.sqrt (clippedEnergy (observedMeasure B) (arcDistance B) u v k) + M) := by
  let μ := observedMeasure B
  let f := fun x => clipped k (arcDistance B u x - arcDistance B v x)
  let g := fun x => ‖tracePart B k u a x - tracePart B k v b x‖^2
  have hf : Integrable (fun x => f x ^ 2) μ :=
    (arc_integrable hB u v hk.le).integrableOn
  have bound : traceMass B k u v a b ≤
      2*(C*M)^2 + 8*C^2*(∫ x, f x^2 ∂μ) := by
    by_cases hg : Integrable g μ
    · have hu := (hi.const_mul (2:ℝ)).add (hf.const_mul (8*C^2))
      have hle : (∫ x, g x ∂μ) ≤
          ∫ x, 2*‖a x-b x‖^2 + 8*C^2*f x^2 ∂μ := by
        refine integral_mono_ae hg hu ?_
        filter_upwards [ha] with x hx
        have h0 : 0 ≤ f x := le_min zero_le_one (mul_nonneg hk.le (abs_nonneg _))
        have h := (phase_pair hk (arcDistance B u x) (arcDistance B v x) (a x) (b x)).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (by change 0 ≤ 2*f x; positivity)))
        refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
        change (‖a x-b x‖ + C*(2*f x))^2 ≤ _
        nlinarith [sq_nonneg (‖a x-b x‖ - 2*C*f x)]
      rw [integral_add (hi.const_mul _) (hf.const_mul _), integral_const_mul,
        integral_const_mul] at hle
      exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) le_rfl)
    · change (∫ x, g x ∂μ) ≤ _
      rw [integral_undef hg]
      have hn : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      positivity
  let I := ∫ x, f x ^ 2 ∂μ
  have hn : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  change _ ≤ 3*C*(Real.sqrt I + M)
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, bound.trans ?_⟩
  change 2*(C*M)^2+8*C^2*I ≤ _
  have he : (Real.sqrt I)^2 = I := Real.sq_sqrt hn
  nlinarith [mul_nonneg (sq_nonneg C) hn, sq_nonneg (C*M),
    mul_nonneg (sq_nonneg C) (mul_nonneg (Real.sqrt_nonneg I) hm),
    congrArg (fun y : ℝ => C^2*y) he]

/-- A transfer bound with a trace remainder plus integrated amplitude
control. A single C works for all medium pairs and all k ≥ 1. -/
def TraceComparison (B : ℝ) (S : Set Helmholtz.Data.Medium) (F : Forward) (C : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ k : ℝ, 1 ≤ k →
    let M := max (twoSize u) (twoSize v)
    ∃ a b : Pair → ℂ, 0 ≤ M ∧
      (∀ᵐ x ∂observedMeasure B, ‖a x‖ ≤ C) ∧
      Integrable (fun x => ‖a x-b x‖^2) (observedMeasure B) ∧
      (∫ x, ‖a x-b x‖^2 ∂observedMeasure B) ≤ (C*M)^2 ∧
      mismatch F u v k ≤ C * (Real.sqrt (traceMass B k u v a b) + k⁻¹)

theorem chord_of_traces {B C : ℝ} {S : Set Helmholtz.Data.Medium} {F : Forward}
    (hB : 0 < B) (hc : 1 ≤ C) (h : TraceComparison B S F C) :
    ChordObservation B S F (C*(3*C)) := by
  intro u hu v hv k hk
  obtain ⟨a,b,hm,ha,hi,hd,ht⟩ := h u hu v hv k hk
  have hp := zero_lt_one.trans_le hk
  have hC := zero_le_one.trans hc
  rw [mul_assoc]
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [mul_add (3*C)]
  exact add_le_add (trace_bound (u:=u) (v:=v) hB hp hC hm ha hi hd)
    (le_mul_of_one_le_left (inv_nonneg.mpr hp.le) (by linarith))
end Helmholtz.Concentration.P1S5Geometry
end
