import GeRigidTouch

/-!
Lemma 5.3, lines 1568–1571. Classification C.
Differentiate a scalar inequality with equality at the fixed initial
endpoint. Squaring removes the singular Euclidean norm derivative.
The arclength factor is included in arc_derivative.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

open Helmholtz.Paper.WKB (pair_derivative)
variable {b s t d : ℝ} {n : Index} {γ : Arc}

theorem positive_length (hb : 1 < b) (hn : CollarMedium b n)
    (h : Admissible b (boundaryPoint b s) (boundaryPoint b t) γ)
    (he : boundaryPoint b s ≠ boundaryPoint b t) : 0 < length n γ := by
  obtain ⟨c,hc,hl⟩ := hn.minimum (zero_lt_one.trans hb)
  have hv := length_controls h hn.1 hc.le (fun u hu ↦ hl _ (h.2.2.2 hu))
    (show (1:ℝ) ∈ seg from ⟨zero_le_one,le_rfl⟩)
  rw [h.2.2.1] at hv
  exact (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr he.symm))).trans_le hv

theorem touching_derivative (hb : 1 < b) (hn : CollarMedium b n)
    (h : Admissible b (boundaryPoint b s) (boundaryPoint b t) γ)
    (hs : constantSpeed n γ) (hm : time b n s t = length n γ)
    (ha : Away b n) (he : boundaryPoint b s ≠ boundaryPoint b t)
    (hd : d ∈ seg) (hu : Starts b s γ d) :
    inner ℝ (γ d-boundaryPoint b s) (arcTangent b s) +
      d*length n γ*entryRate (time b n) s t = 0 := by
  rcases hd.1.eq_or_lt with hz|hz
  · rw [← hz,h.2.1]
    simp
  let f := fun v ↦ γ d - boundaryPoint b v
  let g := fun v ↦ time b n v t - (1-d)*length n γ
  have hd₁ : HasDerivAt f (-arcTangent b s) s :=
    (arc_derivative (zero_lt_one.trans hb) s).const_sub _
  have hd₂ : HasDerivAt g (entryRate (time b n) s t) s :=
    (rate_first ((ha.germ he).diff (by decide))).sub_const _
  have hq : g s = d*length n γ := by unfold g; rw [hm]; ring
  have hp : 0 < g s := by rw [hq]; exact mul_pos hz (positive_length hb hn h he)
  have ht : ∀ᶠ v in 𝓝 s, g v ≤ ‖f v‖ := touching_upper hb hn h hs hd hu
  have hv : ‖f s‖ = g s := by
    apply le_antisymm _ ht.self_of_nhds
    rw [hq]
    exact short_initial h hs hd (hu.free hb hn)
  have hmin : IsLocalMin (fun v ↦ inner ℝ (f v) (f v) - g v*g v) s := by
    filter_upwards [ht,hd₂.continuousAt.tendsto.eventually (Ioi_mem_nhds hp)] with v hv' hv₁
    change inner ℝ (f s) (f s) - g s*g s ≤ inner ℝ (f v) (f v) - g v*g v
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hv]
    nlinarith [show 0 < g v from hv₁]
  have hh := hmin.hasDerivAt_eq_zero ((pair_derivative hd₁ hd₁).sub (hd₂.mul hd₂))
  rw [inner_neg_left,inner_neg_right,real_inner_comm (arcTangent b s),hq] at hh
  change inner ℝ (f s) (arcTangent b s) + _ = _
  rw [real_inner_comm (arcTangent b s)]
  linarith

#print axioms positive_length
#print axioms touching_derivative
end Helmholtz.Simple.Rigidity
end
