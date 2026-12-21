import GeRigidTail

/-!
Lemma 5.3, lines 1568–1571. Classification C.
At any sufficiently short initial subarc of a minimizing optical
ray, its terminal point gives a Euclidean touching upper comparison.
The curve need not depend differentiably on the first endpoint.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {b s t d : ℝ} {n : Index} {x y : Plane} {γ : Arc}

def Starts (b : ℝ) (s : ℝ) (γ : Arc) (d : ℝ) :=
  ∀ u ∈ Icc (0:ℝ) d, ‖γ u-boundaryPoint b s‖ < b-1

theorem starts_near (hb : 1 < b) (h : Admissible b (boundaryPoint b s) y γ) :
    ∀ᶠ d in 𝓝[seg] (0:ℝ), Starts b s γ d := by
  have h₀ : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
  obtain ⟨δ,hδ,hu⟩ := Metric.continuousWithinAt_iff.mp (h.1.continuousOn 0 h₀) (b-1)
    (sub_pos.mpr hb)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with d hd hd'
  intro u h'
  have hh : dist u 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h'.1]
    exact h'.2.trans_lt hd'
  have hw := hu (show u ∈ seg from ⟨h'.1,h'.2.trans hd.2⟩) hh
  rwa [dist_eq_norm,h.2.1] at hw

theorem Starts.free (hh : Starts b s γ d) (hb : 1 < b) (hn : CollarMedium b n) :
    ∀ u ∈ Icc (0:ℝ) d, n (γ u) = 1 := by
  intro u hu
  apply hn.2.2
  have he := norm_sub_le (γ u) (γ u-boundaryPoint b s)
  rw [sub_sub_cancel,boundary_radius (zero_lt_one.trans hb)] at he
  linarith [hh u hu]

theorem touching_upper (hb : 1 < b) (hn : CollarMedium b n)
    (h : Admissible b (boundaryPoint b s) (boundaryPoint b t) γ)
    (hs : constantSpeed n γ) (hd : d ∈ seg) (hu : Starts b s γ d) :
    ∀ᶠ v in 𝓝 s, time b n v t - (1-d)*length n γ ≤ ‖γ d-boundaryPoint b v‖ := by
  have hp := zero_lt_one.trans hb
  have hc : Continuous (fun v ↦ ‖γ d-boundaryPoint b v‖) :=
    (continuous_const.sub (boundary_continuous b)).norm
  have hw := hu d ⟨hd.1,le_rfl⟩
  have hx (v : ℝ) : boundaryPoint b v ∈ disk b := by
    simp [disk,mem_closedBall,boundary_radius hp]
  have hy := h.2.2.2 hd
  filter_upwards [(hc.tendsto s).eventually (Iio_mem_nhds hw)] with v hv
  rw [sub_le_iff_le_add]
  refine (disk_triangle hn.1 (hx v) hy (hx t)).trans (add_le_add ?_ ?_)
  · exact (competitor (disk_chord (hx v) hy) n).trans_eq
      (flat_chord hn (boundary_radius hp v) (le_of_lt hv))
  · exact (competitor (terminal_path h hd) n).trans_eq (terminal_length h hs hd)

#print axioms starts_near
#print axioms Starts.free
#print axioms touching_upper
end Helmholtz.Simple.Rigidity
end
