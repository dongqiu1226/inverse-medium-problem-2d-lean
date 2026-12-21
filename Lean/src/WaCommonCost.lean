import WaUnitCost

/-! Lemma 2.2. Control of the multiplier on a C¹ neighborhood including
smoothed coefficients supported in the enlarged exterior disk. -/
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

variable {m n f γ : Coef} {a B N R L ε : ℝ}

theorem budget_nonneg (ha : 0 < a) (hB : 0 ≤ B) (hN : 0 ≤ N) :
    0 ≤ budget a B N := by
  unfold budget
  positivity

theorem profile_cost (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ γ)
    (hm : ContDiff ℝ 1 m) (ha : 0 < a) (hb : ∀ x, a ≤ m x)
    (hn : ∀ x, ‖fderiv ℝ m x‖ ≤ N) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (h : ∀ x : Node, ‖x‖ ≤ R → profileSize f γ x ≤ B) (L : ℝ) :
    CoefficientCost m f (weight m f γ) R L (max (2*L*R) (budget a B N)) := by
  have hh := le_max_right (2*L*R) (budget a B N)
  refine ⟨le_max_left _ _,?_,?_,?_⟩
  · intro x hx v
    have ht : B/a ≤ budget a B N := by
      unfold budget
      exact (le_add_of_nonneg_right hB).trans (le_add_of_nonneg_right (by positivity))
    exact (dir_ratio ha (hb x) (profile_parts (h x hx)).1 v).trans
      (mul_le_mul_of_nonneg_right (ht.trans hh) (norm_nonneg _))
  · intro x hx
    exact (weight_size ha (hb x) hB hN (h x hx)).trans hh
  · intro x hx v
    exact (derivative_size hf hg hm ha hb (hn x) hB hN (h x hx) v).trans
      (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

theorem derivative_near (hm : ContDiff ℝ 1 m) (hε : 0 < ε) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ n : Coef, flatOutside n (3/2) → NearBall m n 3 ε →
      ∀ x, ‖fderiv ℝ n x‖ ≤ N := by
  have hd := (contDiff_one_iff_fderiv.mp hm).2
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Node) 3).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨max 0 (ε+D),le_max_left _ _,?_⟩
  intro n hn h x
  rcases le_or_gt ‖x‖ 3 with hx | hx
  · have h₁ := (h x hx).2
    have h₂ := hD x (by simpa [Metric.mem_closedBall] using hx)
    have h₃ := norm_sub_le (fderiv ℝ n x - fderiv ℝ m x) (-fderiv ℝ m x)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h₃
    exact (h₃.trans (add_le_add h₁ h₂)).trans (le_max_right _ _)
  · rw [flat_derivative hn (by linarith : 3/2 < ‖x‖),norm_zero]
    exact le_max_left _ _

#print axioms budget_nonneg
#print axioms profile_cost
#print axioms derivative_near
end Helmholtz.WaveWindow.Control
end
