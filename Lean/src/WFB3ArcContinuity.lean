import P1S5Paper59
import P1S5JoinPath
import P1S5AdjointTests

/-!
The observation inequality immediately before Lemma 5.9. Prove
integrability of the clipped travel-time error on the actual arc
measure. The optical distance is Lipschitz on pairs of endpoints,
even without simplicity or a minimizing ray.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.P1S5Join (join_length join_path)
open Helmholtz.P1ChordArea (Pair)
open Helmholtz.Concentration.Lines.Endpoint (circlePoint circlePoint_norm)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Interfaces.RayForms (boundary_finite)
open Helmholtz.Simple (clippedEnergy OpticalUpper)
open Helmholtz.P1S5Flow (twoSize)
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1200000

variable {B R : ℝ} {n : Plane → ℝ} {x y z w : Plane}

theorem linear_path (hx : x ∈ disk B) (hy : y ∈ disk B) :
    Admissible B x y (fun t => x+t • (y-x)) := by
  refine ⟨by fun_prop,by simp,by simp,?_⟩
  intro t ht
  have he : x+t • (y-x) = (1-t) • x+t • y := by
    rw [smul_sub,sub_smul,one_smul]
    abel
  dsimp
  rw [he]
  exact convex_closedBall 0 B hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem linear_cost (hx : x ∈ disk B) (hy : y ∈ disk B)
    (hR : 0 ≤ R) (h : ∀ z ∈ disk B, Real.sqrt (n z) ≤ R) :
    length n (fun t => x+t • (y-x)) ≤ R*‖y-x‖ := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => x+t • (y-x)) (y-x) s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const (y-x)).const_add x
  apply integral_below (by positivity)
  intro t ht
  rw [speed_global (fun s => (hd s).differentiableAt) ht,(hd t).deriv,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (h _ ((linear_path hx hy).2.2.2 ht)) (norm_nonneg _)

theorem distance_endpoints (hx : x ∈ disk B) (hy : y ∈ disk B)
    (hz : z ∈ disk B) (hw : w ∈ disk B) (hn : ContinuousOn n (disk B))
    (hR : 0 ≤ R) (h : ∀ z ∈ disk B, Real.sqrt (n z) ≤ R) :
    distance B x y n - distance B z w n ≤ R*(‖z-x‖+‖y-w‖) := by
  suffices h' : distance B x y n - R*(‖z-x‖+‖y-w‖) ≤ distance B z w n by linarith
  refine le_csInf ⟨_,_,linear_path hz hw,rfl⟩ ?_
  rintro L ⟨γ,hγ,rfl⟩
  have hu := competitor (join_path (join_path (linear_path hx hz) hγ) (linear_path hw hy)) n
  rw [join_length (join_path (linear_path hx hz) hγ) (linear_path hw hy) hn,
    join_length (linear_path hx hz) hγ hn] at hu
  linarith only [hu,linear_cost hx hz hR h,linear_cost hw hy hR h]

theorem arc_continuous (hB : 0 < B) (u : Helmholtz.Data.Medium) :
    Continuous (arcDistance B u) := by
  obtain ⟨R,h⟩ := (isCompact_closedBall (0:Plane) B).exists_bound_of_continuousOn
    u.cont.sqrt.continuousOn
  have hR : 0 ≤ R := (norm_nonneg _).trans (h 0 (mem_closedBall_self hB.le))
  have hs (z : Plane) (hz : z ∈ disk B) : Real.sqrt (u.n z) ≤ R :=
    (le_abs_self _).trans (h z hz)
  have hc (s : ℝ) : circlePoint B s ∈ disk B :=
    mem_closedBall_zero_iff.mpr (circlePoint_norm hB _).le
  have hh (q r : Pair) : arcDistance B u q - arcDistance B u r ≤ 2*R*dist q r := by
    refine (distance_endpoints (hc q.1) (hc q.2) (hc r.1) (hc r.2)
      u.cont.continuousOn hR hs).trans ?_
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    have h₁ := arc_distance hB r.1 q.1
    rw [abs_sub_comm] at h₁
    have h₂ := arc_distance hB q.2 r.2
    have h₃ := add_le_add (h₁.trans (le_max_left _ |q.2-r.2|))
      (h₂.trans (le_max_right |q.1-r.1| _))
    exact (mul_le_mul_of_nonneg_left h₃ hR).trans_eq (by ring)
  suffices LipschitzWith ⟨2*R,by positivity⟩ (arcDistance B u) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro q r
  rw [Real.dist_eq]
  have hr := hh r q
  rw [dist_comm] at hr
  exact abs_sub_le_iff.mpr ⟨hh q r,hr⟩

theorem arc_integrable (hB : 0 < B) (u v : Helmholtz.Data.Medium)
    {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun x => (min 1 (k * |arcDistance B u x - arcDistance B v x|))^2)
      (boundaryMeasure B) := by
  let : IsFiniteMeasure (boundaryMeasure B) := boundary_finite B
  have hc := ((arc_continuous hB u).sub (arc_continuous hB v)).abs
  have ht : Continuous (fun x => (min 1 (k * |arcDistance B u x - arcDistance B v x|))^2) :=
    (continuous_const.min (continuous_const.mul hc)).pow 2
  apply (integrable_const (1:ℝ)).mono' ht.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (le_min zero_le_one (mul_nonneg hk (abs_nonneg _))) (min_le_left _ _)

def observedChords (B : ℝ) : Set Pair :=
  {q | ∃ t ∈ seg, ‖(1-t) • circlePoint B q.1 + t • circlePoint B q.2‖ ≤ 1/2}

def ChordObservation (B : ℝ) (S : Set Helmholtz.Data.Medium)
    (F : Helmholtz.Data.Forward) (D : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ k : ℝ, 1 ≤ k →
    Helmholtz.Data.mismatch F u v k ≤ D *
      (Real.sqrt (clippedEnergy ((boundaryMeasure B).restrict (observedChords B))
        (arcDistance B) u v k) + max (twoSize u) (twoSize v) + k⁻¹)

theorem optical_of_chord (hB : 0 < B)
    {S : Set Helmholtz.Data.Medium} {F : Helmholtz.Data.Forward} {D : ℝ}
    (hD : 0 ≤ D) (ho : ChordObservation B S F D) :
    OpticalUpper (boundaryMeasure B) S F twoSize (arcDistance B) D := by
  intro u hu v hv k hk
  have hi := arc_integrable hB u v (zero_le_one.trans hk)
  refine ⟨hi,(ho u hu v hv k hk).trans (mul_le_mul_of_nonneg_left ?_ hD)⟩
  have hle : clippedEnergy ((boundaryMeasure B).restrict (observedChords B))
      (arcDistance B) u v k ≤ clippedEnergy (boundaryMeasure B) (arcDistance B) u v k :=
    setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
  exact add_le_add (add_le_add (Real.sqrt_le_sqrt hle) le_rfl) le_rfl

#print axioms linear_path
#print axioms linear_cost
#print axioms distance_endpoints
#print axioms arc_continuous
#print axioms arc_integrable
#print axioms optical_of_chord
end Helmholtz.Concentration.P1S5Geometry
end
