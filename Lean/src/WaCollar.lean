import WaReinforce

/-! Lemma 2.2. A collar outside the compact support of the geometric
potential. The comparison coefficient rises only after the old Hessian
has vanished. This makes the boundary correction exactly L/2. -/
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

def EventuallyZero (f : Coef) (b : ℝ) := ∀ x : Node, b < ‖x‖ → f x = 0

theorem collar_radius {f : Coef} (hf : HasCompactSupport f) (S : ℝ) :
    ∃ b : ℝ, 3 < b ∧ S < b ∧ EventuallyZero f b := by
  have h : IsCompact (tsupport f) := hf
  obtain ⟨b,hb,hs⟩ := h.isBounded.subset_closedBall_lt (max 3 S) (0:Node)
  refine ⟨b,(le_max_left _ _).trans_lt hb,(le_max_right _ _).trans_lt hb,?_⟩
  intro x hx
  by_contra hn
  have ht : x ∈ tsupport f := subset_closure (show x ∈ Function.support f from hn)
  have := Metric.mem_closedBall.mp (hs ht)
  rw [dist_zero_right] at this
  exact (not_le.mpr hx) this

theorem vanish_jet {f : Coef} {b : ℝ} (hf : EventuallyZero f b) {x : Node} (hx : b < ‖x‖) :
    fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0 := by
  have h : f =ᶠ[𝓝 x] (fun _ ↦ (0:ℝ)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hf y hy
  have h' : fderiv ℝ f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]
    simp
  exact ⟨h'.self_of_nhds,by rw [h'.fderiv_eq]; simp⟩

def floorField (b c L : ℝ) : Coef := fun x ↦
  c+(L-c)*Real.smoothTransition (shiftRadius x-(b^2/2-2))

theorem floor_smooth (b c L : ℝ) : ContDiff ℝ ∞ (floorField b c L) := by
  unfold floorField
  apply ContDiff.add contDiff_const
  apply ContDiff.mul contDiff_const
  exact Real.smoothTransition.contDiff.comp (smooth_radius.sub contDiff_const)

theorem floor_bounds {c L : ℝ} (h : c ≤ L) (b : ℝ) (x : Node) :
    c ≤ floorField b c L x ∧ floorField b c L x ≤ L := by
  unfold floorField
  generalize shiftRadius x - (b^2/2-2) = t
  have hL := sub_nonneg.mpr h
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hL (Real.smoothTransition.nonneg _))
  · linarith [mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) hL]

#print axioms collar_radius
#print axioms vanish_jet
#print axioms floor_smooth
#print axioms floor_bounds
end Helmholtz.WaveWindow.Control
end
