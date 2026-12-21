import WaFlux
import CnTotalDifference

/-! Lemma 2.2, lines 482–489. The inhomogeneous field is the scattered
part of the Herglotz superposition, with the source identically zero outside
the contrast support. The operators include the same disk restriction. -/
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
open Helmholtz.Paper.SmoothRows Helmholtz.Direct.Cut
open Helmholtz.Direct.Comparison (Herglotz defect total_difference)
open Helmholtz.Radial.Circle (CircleL2)
variable {V W : Synthesis} {U : Node → ℝ → ℂ}

def FreeSynthesis (W : Synthesis) (k S : ℝ) :=
  ∀ g : CircleL2, ∀ᵐ x : Node, W g x = (ball S).indicator (planeWaves k g) x

def CutTotal (V : Synthesis) (U : Node → ℝ → ℂ) (S : ℝ) :=
  ∀ g : CircleL2, ∀ᵐ x : Node, V g x = (ball S).indicator (synthesisValue U g) x

theorem defect_support (hn : flatOutside n (3/2)) (hS : 3/2 < S)
    (k : ℝ) (u : Field) : tsupport (defect n k u) ⊆ Metric.closedBall (0:Node) S := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hg
  have hs : S < ‖x‖ := by simpa [Metric.mem_closedBall] using hg
  exact hx (by simp [defect,hn x (hS.trans hs)])

theorem defect_applied (hn : flatOutside n (3/2)) (hS : 3/2 < S)
    (hw : FreeSynthesis W k S) (hA : Contrast n 1 A) (g : CircleL2) :
    ∀ᵐ x : Node, defect n k (planeWaves k g) x =
      (ball S).indicator (fun y ↦ strength k A (W g) y) x := by
  filter_upwards [hw g,contrast_action hA k (W g)] with x hx he
  by_cases hs : x ∈ ball S
  · rw [indicator_of_mem hs] at hx ⊢
    simp only [he,hx,defect,Pi.one_apply,Complex.ofReal_one]
  · have ht := hS.trans_le (le_of_not_gt (mt mem_ball.mpr hs))
    rw [indicator_of_notMem hs]
    simp [defect,hn x ht]

theorem scatter_disk (hP : Herglotz) (hk : 0 < k) (hS : 3/2 < S)
    {a : ℝ} (ha : 0 < a) (hn : Eligible a n) (hU : totalSolution n k U)
    (hw : FreeSynthesis W k S) (hA : Contrast n 1 A) (g : CircleL2) :
    OutgoingDisk n (synthesisValue U g-planeWaves k g)
      (defect n k (planeWaves k g)) k S := by
  have h := defect_applied hn.2.2 hS hw hA g
  have hi := (Lp.memLp (strength k A (W g))).indicator
    (show MeasurableSet (ball S) from Metric.isOpen_ball.measurableSet)
  obtain ⟨he,hr⟩ := total_difference hP hk hU g
  exact ⟨hk,hS,hn.1,fun x ↦ ha.trans_le (hn.2.1 x),hn.2.2,
    (hU g).1.sub (hP k hk g).1,hi.ae_eq (Filter.EventuallyEq.symm h),defect_support hn.2.2 hS _ _,he,hr⟩

theorem scattered_formula (hd : DiskUnique) (hP : Herglotz) (hk : 0 < k) (hS : 3/2 < S)
    {a : ℝ} (ha : 0 < a) (hn : Eligible a n) (hU : totalSolution n k U)
    (hw : FreeSynthesis W k S) (hv : CutTotal V U S)
    (hA : Contrast n 1 A) (hR : Canonical R n k S) :
    TotalCorrection R (strength k A) V W := by
  intro g
  have he := same_solution hd hR (scatter_disk hP hk hS ha hn hU hw hA g)
    (defect_applied hn.2.2 hS hw hA g)
  apply Lp.ext
  filter_upwards [he,hv g,hw g,Lp.coeFn_add (W g) (R (strength k A (W g)))]
    with x hx h₁ h₂ h₃
  rw [h₁,h₃,Pi.add_apply,hx,h₂]
  by_cases hs : x ∈ ball S
  · simp only [indicator_of_mem hs,Pi.sub_apply]
    abel
  · simp [indicator_of_notMem hs]

#print axioms defect_support
#print axioms defect_applied
#print axioms scatter_disk
#print axioms scattered_formula
end Helmholtz.WaveWindow.Control
end
