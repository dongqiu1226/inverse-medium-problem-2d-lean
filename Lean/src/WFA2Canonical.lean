import WFA2Volume
import WaLow
import CnComparisonTheorem

/-!
Fixed-medium operator continuity for the angular data.
The global floor comes from compactness of the closed unit disk.
The perturbation maps use actual pointwise multiplication on whole-plane L².
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control
open Helmholtz.WaveWindow.FirstWave.PlanarTests (mult mult_ae multField)
namespace Helmholtz.WFA2

variable {n : Medium} {a S : ℝ}

theorem eligible_of_original (hn : OriginalMedium n) :
    ∃ a : ℝ, 0 < a ∧ Eligible a n := by
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : Plane) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hn.1.continuous.continuousOn
  refine ⟨min (n z) 1, lt_min (hn.2.1 z) zero_lt_one, hn.1, ?_, ?_⟩
  · intro x
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · exact (min_le_left _ _).trans (hz (show x ∈ Metric.closedBall (0 : Plane) 1 by
        simpa [Metric.mem_closedBall] using hx))
    rw [hn.2.2 _ hx]
    exact min_le_right _ _
  · exact fun x hx ↦ hn.2.2 _ (by linarith)

theorem contrast_exists (hc : Continuous n) {b : ℝ} (hf : ∀ x, b < ‖x‖ → n x = 1)
    (hb : 0 ≤ b) : ∃ P : Resolvent, Contrast n 1 P := by
  let q := fun x ↦ n x - 1
  have hq : Continuous q := hc.sub continuous_const
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : Plane) b).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hb⟩ hq.abs.continuousOn
  have ht (x : Plane) : |q x| ≤ |q z| := by
    rcases le_or_gt ‖x‖ b with hx | hx
    · exact hz (show x ∈ Metric.closedBall (0 : Plane) b by
        simpa [Metric.mem_closedBall] using hx)
    simpa [q, hf x hx] using abs_nonneg (q z)
  refine ⟨mult hq.measurable ht, ?_⟩
  intro f
  filter_upwards [mult_ae hq.measurable ht f] with x hx
  simpa only [multField, q, Complex.ofReal_sub, Pi.one_apply] using hx

theorem contrasts {A : Set Medium} (hA : ∀ n ∈ A, Eligible a n) :
    ∃ P : Medium → Resolvent, HasContrast A P := by
  have hh (m : Medium) : ∃ P : Resolvent, m ∈ A → Contrast m 1 P := by
    by_cases hm : m ∈ A
    · obtain ⟨P, hP⟩ := contrast_exists (hA m hm).1.continuous (hA m hm).2.2
        (by norm_num)
      exact ⟨P, fun _ ↦ hP⟩
    exact ⟨0, fun h ↦ (hm h).elim⟩
  choose P hP using hh
  exact ⟨P, hP⟩

theorem canonical_continuous {P : Resolvent} {R G : ℝ → Resolvent}
    (hd : DiskUnique) (ha : 0 < a) (hn : Eligible a n)
    (hg : FreeCut S G) (hp : Contrast n 1 P)
    (hr : ∀ t : ℝ, 0 < t → Canonical (R t) n t S)
    {k : ℝ} (hk : 0 < k) : ContinuousAt R k := by
  have hb : ContinuousAt (fun t ↦ strength t P) k :=
    (Complex.continuous_ofReal.pow 2).continuousAt.smul continuousAt_const
  exact volume_continuous hk (hg k hk).2 hb
    (fun t ht ↦ volume_left hd (hr t ht) (hg t ht).1 hp)
    (fun t ht ↦ volume_right hd (hr t ht) (hg t ht).1 hp ha hn)

#print axioms eligible_of_original
#print axioms contrast_exists
#print axioms contrasts
#print axioms canonical_continuous
end Helmholtz.WFA2
end
