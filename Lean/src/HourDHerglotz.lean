import HourDWeak
import CnAngularSwap

/-! The normalized Herglotz integral is a free solution for every
angular L² datum. Test against compactly supported smooth functions
before exchanging angle and space. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison Helmholtz.Direct.Acoustic
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.SmoothRows (rawForced)
namespace Helmholtz.HourD

theorem compact_lap {φ : Field} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    Continuous (lap φ) ∧ HasCompactSupport (lap φ) := by
  have he : lap φ = dx 0 (dx 0 φ) + dx 1 (dx 1 φ) := funext (lap_dx hφ)
  rw [he]
  exact ⟨(dx_smooth 0 (dx_smooth 0 hφ)).continuous.add
    (dx_smooth 1 (dx_smooth 1 hφ)).continuous,
    (dx_compact 0 (dx_compact 0 hs)).add (dx_compact 1 (dx_compact 1 hs))⟩

theorem weak_incident (k θ : ℝ) : rawForced k 1 (inc k θ) 0 := by
  apply classical_forced (incident_smooth k θ)
  intro x
  simp [Helmholtz.Direct.Comparison.residual,laplace_inc]

theorem herglotz : Herglotz := by
  intro k _ g
  rw [← incoming_eq]
  have hc : Continuous (Function.uncurry (incoming k)) := incident_joint k
  have hu := synthesis_cont hc g
  refine ⟨hu,?_⟩
  intro φ ht hs
  let a := fun x => -lap φ x - (k:ℂ)^2 * φ x
  obtain ⟨hl,hl'⟩ := compact_lap ht hs
  have ha : Continuous a := hl.neg.sub (continuous_const.mul ht.continuous)
  have hs' : HasCompactSupport a := hl'.neg.sub hs.mul_left
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport a) from hs').exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Plane => x) (tsupport a))
  have ho (y : Plane) (hy : max R 0 < ‖y‖) : a y = 0 := by
    by_contra hh
    exact (not_lt_of_ge (hR y (subset_tsupport _ hh))) ((le_max_left _ _).trans_lt hy)
  have hz (θ : ℝ) : (∫ x, a x * incoming k x θ) = 0 := by
    have h := (weak_incident k θ φ ht hs).2
    simpa [a,incoming,mul_comm] using h
  have hi := (ha.mul hu).integrable_of_hasCompactSupport (μ := volume) hs'.mul_right
  have he : zeroTest (fun x => a x * synthesisValue (incoming k) g x) := by
    refine ⟨hi,?_⟩
    rw [multiplier_swap hc (le_max_right R 0) (ha.integrable_of_hasCompactSupport hs') ho]
    simp [hz,averageTurn]
  apply he.change
  filter_upwards with x
  simp [a,mul_comm]

#print axioms herglotz
end Helmholtz.HourD
end
