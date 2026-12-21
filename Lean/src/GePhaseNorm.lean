import PhaseObservation

/-!
Lemma 5.4, lines 1585–1617. Classification A/C.
Arc-length coordinates on both boundary circles. The L¹ gradient
uses the Euclidean norm and H¹ is the inhomogeneous Sobolev norm.
The seminorm in the last estimate is only the entry derivative.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def opposite (w : Phase) (s t : ℝ) := w t s
def second (w : Phase) (s t : ℝ) := deriv (w s) t

def firstRegular (w : Phase) : Prop :=
  Joint w ∧ Joint (tangent w) ∧ Joint (second w) ∧
  (∀ s t, DifferentiableAt ℝ (fun a ↦ w a t) s) ∧
  ∀ s t, DifferentiableAt ℝ (w s) t

def absP (w : Phase) (s t : ℝ) := |w s t|
def sqP (w : Phase) (s t : ℝ) := w s t ^ 2

def gradSize (w : Phase) (s t : ℝ) :=
  Real.sqrt ((tangent w s t)^2 + (second w s t)^2)

def oneNorm (L : ℝ) (w : Phase) := boxMass L (absP w)
def twoNorm (L : ℝ) (w : Phase) := Real.sqrt (energy L w)
def gradientOne (L : ℝ) (w : Phase) := boxMass L (gradSize w)
def sobOne (L : ℝ) (w : Phase) :=
  Real.sqrt (energy L w + energy L (tangent w) + energy L (second w))

def gradientLe (w : Phase) (M : ℝ) : Prop :=
  ∀ s t : ℝ, |tangent w s t| ≤ M ∧ |second w s t| ≤ M

variable {L : ℝ} {w : Phase}

theorem firstRegular.opposite (hw : firstRegular w) :
    firstRegular (opposite w) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := hw
  exact ⟨ha.comp continuous_swap,hc.comp continuous_swap,hb.comp continuous_swap,
    fun s t ↦ he t s,fun s t ↦ hd t s⟩

theorem joint_sq (hw : Joint w) : Joint (sqP w) := hw.pow 2
theorem joint_abs (hw : Joint w) : Joint (absP w) := hw.abs
theorem firstRegular.gradient (hw : firstRegular w) : Joint (gradSize w) :=
  Real.continuous_sqrt.comp ((hw.2.1.pow 2).add (hw.2.2.1.pow 2))

theorem box_nonneg (hL : 0 ≤ L) (hw : Joint w) (hp : ∀ s t, 0 ≤ w s t) :
    0 ≤ boxMass L w := by
  have h := box_mono (G := fun _ _ ↦ 0) continuous_const hw hL
    (fun s _ t _ ↦ hp s t)
  simpa [boxMass] using h

theorem energy_nonneg (hL : 0 ≤ L) (hw : Joint w) : 0 ≤ energy L w :=
  box_nonneg hL (joint_sq hw) (fun s t ↦ sq_nonneg _)

theorem two_sq (hL : 0 ≤ L) (hw : Joint w) :
    twoNorm L w ^ 2 = energy L w :=
  Real.sq_sqrt (energy_nonneg hL hw)

theorem two_nonneg (L : ℝ) (w : Phase) : 0 ≤ twoNorm L w := Real.sqrt_nonneg _

theorem one_nonneg (hL : 0 ≤ L) (hw : Joint w) : 0 ≤ oneNorm L w :=
  box_nonneg hL (joint_abs hw) (fun s t ↦ abs_nonneg _)

theorem two_add {f g : Phase} (hL : 0 ≤ L) (hf : Joint f) (hg : Joint g) :
    twoNorm L (f+g) ≤ 2*(twoNorm L f + twoNorm L g) := by
  have ha := joint_sq hf
  have hb := joint_sq hg
  have hs : Joint (f+g) := hf.add hg
  have hh : energy L (f+g) ≤ 2*(energy L f + energy L g) := by
    change boxMass L (sqP (f+g)) ≤ 2*(boxMass L (sqP f) + boxMass L (sqP g))
    rw [← box_add ha hb hL,← box_scale]
    refine box_mono (joint_sq hs) ?_ hL ?_
    · exact (continuous_const (y := (2:ℝ))).mul (ha.add hb)
    intro s _ t _
    simp only [sqP,Pi.add_apply]
    nlinarith [sq_nonneg (f s t-g s t)]
  rw [← two_sq hL hs,← two_sq hL hf,← two_sq hL hg] at hh
  have h₁ := two_nonneg L (f+g)
  have h₂ := two_nonneg L f
  have h₃ := two_nonneg L g
  nlinarith [mul_nonneg h₂ h₃]

#print axioms firstRegular.opposite
#print axioms joint_sq
#print axioms joint_abs
#print axioms firstRegular.gradient
#print axioms box_nonneg
#print axioms energy_nonneg
#print axioms two_sq
#print axioms two_nonneg
#print axioms one_nonneg
#print axioms two_add
end Helmholtz.Simple.PhaseLift.Single
end
