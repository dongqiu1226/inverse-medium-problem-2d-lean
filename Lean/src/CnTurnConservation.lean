import CnTurnForm

/-!
Appendix A, lines 2752–2755. Invariance of signed winding for a smooth homotopy of periodic unit directions.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


variable {x y : Scalar} {L t u : ℝ}

def stripSmooth (x : Scalar) (L : ℝ) :=
  ∀ t ∈ Icc 0 L, ∀ u, ContDiffAt ℝ ∞ (unpair x) (t,u)

theorem stripSmooth.local_at (hx : stripSmooth x L) (ht : t ∈ Ioo 0 L) (u : ℝ) :
    smoothNear x (t,u) := by
  have h : ∀ᶠ z : Axes in 𝓝 (t,u), z.1 ∈ Icc 0 L :=
    continuous_fst.continuousAt.eventually (Icc_mem_nhds ht.1 ht.2)
  exact h.mono fun z hz ↦ hx _ hz _

theorem stripSmooth.t_periodic (hx : ∀ t ∈ Icc 0 L, Function.Periodic (x t) 1)
    (ht : t ∈ Ioo 0 L) : T x t 1 = T x t 0 := by
  have h : (fun s ↦ x s 1) =ᶠ[𝓝 t] (fun s ↦ x s 0) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simpa using hx s hs 0
  exact h.deriv_eq

theorem zero_turn (hx : stripSmooth x L) (hy : stripSmooth y L)
    (hp : ∀ t ∈ Icc 0 L, Function.Periodic (x t) 1)
    (hq : ∀ t ∈ Icc 0 L, Function.Periodic (y t) 1)
    (ht : t ∈ Ioo 0 L) : averageU (U (turnT x y)) t = 0 := by
  have hi (u : ℝ) := turn_smooth (hx.local_at ht u) (hy.local_at ht u)
  have hc : Continuous (U (turnT x y) t) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (near_partial (hi u)).2.once.second.continuousAt
  have h₁ := hp t (Ioo_subset_Icc_self ht) 0
  have h₂ := hq t (Ioo_subset_Icc_self ht) 0
  rw [zero_add] at h₁ h₂
  rw [averageU,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ (hi u).once.second)
    (hc.intervalIntegrable _ _)]
  simp only [turnT,h₁,h₂,stripSmooth.t_periodic hp ht,stripSmooth.t_periodic hq ht,sub_self]

theorem invariant (hL : 0 ≤ L) (hx : stripSmooth x L) (hy : stripSmooth y L)
    (hp : ∀ t ∈ Icc 0 L, Function.Periodic (x t) 1)
    (hq : ∀ t ∈ Icc 0 L, Function.Periodic (y t) 1)
    (hn : ∀ t ∈ Icc 0 L, ∀ u, (x t u)^2+(y t u)^2=1) :
    averageU (turnU x y) L = averageU (turnU x y) 0 := by
  have h₁ : ContinuousOn (unpair x) (box L) :=
    fun z hz ↦ (hx _ hz.1 _).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (unpair y) (box L) :=
    fun z hz ↦ (hy _ hz.1 _).continuousAt.continuousWithinAt
  have hc : ContinuousOn (unpair (turnU x y)) (box L) :=
    (h₁.mul (upper_continuity hy)).sub (h₂.mul (upper_continuity hx))
  have hg : ContinuousOn (unpair (U (turnT x y))) (openTimes L) := by
    intro z hz
    have hi := turn_smooth (hx.local_at hz.1 z.2) (hy.local_at hz.1 z.2)
    exact (near_partial hi).2.here.continuousAt.continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ Ioo 0 L) : HasDerivAt (averageU (turnU x y)) 0 s := by
    rw [← zero_turn hx hy hp hq hs]
    refine average_deriv hc hg ?_ hs
    intro b hb v _
    exact closed_turn (hx.local_at hb v) (hy.local_at hb v)
      ((show ∀ᶠ t in 𝓝 b, t ∈ Icc 0 L from Icc_mem_nhds hb.1 hb.2).mono hn)
  have hF := average_local hL hc
  have hLL : L ∈ Icc 0 L := ⟨hL,le_rfl⟩
  apply le_antisymm
  · exact neg_le_neg_iff.mp (growth hF.neg hLL (fun s hs ↦ ⟨_,(hd s hs).neg,by simp⟩))
  · exact growth hF hLL (fun s hs ↦ ⟨_,hd s hs,le_rfl⟩)

#print axioms stripSmooth.local_at
#print axioms stripSmooth.t_periodic
#print axioms zero_turn
#print axioms invariant

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
