import WaContrast

/-! Lemma 2.2, lines 445 and 482–484. Exchange the coefficient in the weak
PDE. The source is modified before truncation. No resolvent identity is
assumed as an input. -/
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
variable {n m : Coef} {u F : Field} {k S : ℝ} {R G A : Resolvent}

def shifted (n m : Coef) (u F : Field) (k : ℝ) : Field := fun x ↦
  F x + (k:ℂ)^2*((n x:ℂ)-(m x:ℂ))*u x

theorem shift_equation (h : rawForced k n u F) (m : Coef) :
    rawForced k m u (shifted n m u F k) := by
  intro φ hφ hc
  let d := Helmholtz.Concentration.LocalResolvent.lap φ
  have he :
      (fun x ↦ u x*(-d x-(k:ℂ)^2*(m x:ℂ)*φ x)-shifted n m u F k x*φ x) =
      (fun x ↦ u x*(-d x-(k:ℂ)^2*(n x:ℂ)*φ x)-F x*φ x) := by
    funext x
    unfold shifted
    ring
  dsimp only
  unfold d at he
  rw [he]
  exact h φ hφ hc

theorem shift_support (h : OutgoingDisk n u F k S)
    (hm : flatOutside m (3/2)) :
    tsupport (shifted n m u F k) ⊆ Metric.closedBall (0:Node) S := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hg
  have hs : S < ‖x‖ := by
    simpa [Metric.mem_closedBall] using hg
  have ht := h.radius.trans hs
  have hz : F x = 0 := by
    by_contra hh
    exact hg (h.compactF (subset_closure (show x ∈ Function.support F from hh)))
  exact hx (by simp [shifted,hz,h.flat x ht,hm x ht])

theorem shift_data {f : Ltwo} (hA : Contrast n m A) (k : ℝ)
    (hu : ∀ᵐ x : Node, R f x = (ball S).indicator u x)
    (hf : ∀ᵐ x : Node, F x = (ball S).indicator (fun y ↦ f y) x)
    (hn : flatOutside n (3/2)) (hm : flatOutside m (3/2)) (hS : 3/2 < S) :
    ∀ᵐ x : Node, shifted n m u F k x =
      (ball S).indicator (fun y ↦ (f + strength k A (R f)) y) x := by
  filter_upwards [hu,hf,contrast_action hA k (R f),
    Lp.coeFn_add f (strength k A (R f))] with x hx he ha hd
  by_cases hs : x ∈ ball S
  · rw [indicator_of_mem hs] at hx he ⊢
    rw [hd,Pi.add_apply,ha,hx,shifted,he]
  · have ht := hS.trans_le (le_of_not_gt (mt mem_ball.mpr hs))
    rw [indicator_of_notMem hs] at he ⊢
    simp [shifted,he,hn x ht,hm x ht]

theorem shift_outgoing (h : OutgoingDisk n u F k S) {a : ℝ}
    (ha : 0 < a) (hm : Eligible a m) {f : Ltwo}
    (he : ∀ᵐ x : Node, shifted n m u F k x =
      (ball S).indicator (fun y ↦ f y) x) :
    OutgoingDisk m u (shifted n m u F k) k S := by
  have hf := (Lp.memLp f).indicator (show MeasurableSet (ball S) from Metric.isOpen_ball.measurableSet)
  exact ⟨h.positive,h.radius,hm.1,fun x ↦ ha.trans_le (hm.2.1 x),hm.2.2,
    h.continuousU,hf.ae_eq (Filter.EventuallyEq.symm he),(shift_support h hm.2.2),shift_equation h.weak m,h.outgoing⟩

#print axioms shift_equation
#print axioms shift_support
#print axioms shift_data
#print axioms shift_outgoing
end Helmholtz.WaveWindow.Control
end
