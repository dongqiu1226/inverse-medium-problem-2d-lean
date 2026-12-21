import CnWeakProduct

/-!
Lemmas 3.1–3.2. Local H² in a disk is encoded by genuine weak partials
through order two. The L² witnesses can be zero outside the disk. The
continuous representative is used only for evaluations, with no differentiability
assumed of it. The sum of seven norms is equivalent to the Hilbert Sobolev norm.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent


def zeroTest (a : Field) : Prop := Integrable a ∧ (∫ x, a x) = 0

theorem zeroTest.add {a b : Field} (ha : zeroTest a) (hb : zeroTest b) :
    zeroTest (a+b) := by
  refine ⟨ha.1.add hb.1,?_⟩
  simp only [Pi.add_apply,integral_add ha.1 hb.1,ha.2,hb.2,add_zero]

theorem zeroTest.scale {a : Field} (ha : zeroTest a) (c : ℂ) :
    zeroTest (fun x ↦ c*a x) := by
  refine ⟨ha.1.const_mul c,?_⟩
  rw [integral_const_mul,ha.2,mul_zero]

def Here (r : ℝ) (φ : Field) :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball r

def WeakPartial (r : ℝ) (i : Fin 2) (u v : Field) :=
  ∀ φ, Here r φ → zeroTest (fun x ↦ u x*dx i φ x + v x*φ x)

def LocalEquation (r : ℝ) (n : Medium) (z : ℂ) (u : Field) :=
  ∀ φ, Here r φ → zeroTest (fun x ↦ u x*(-lap φ x-z^2*(n x:ℂ)*φ x))

abbrev FirstJet := Fin 2 → Space
abbrev SecondJet := Fin 2 → Fin 2 → Space

def jetNorm (r : ℝ) (u : Field) (D : FirstJet) (Q : SecondJet) :=
  diskNorm r u+‖D 0‖+‖D 1‖+‖Q 0 0‖+‖Q 0 1‖+‖Q 1 0‖+‖Q 1 1‖

def Htwo (r : ℝ) (u : Field) (M : ℝ) :=
  Continuous u ∧ ∃ D : FirstJet, ∃ Q : SecondJet,
    (∀ i, WeakPartial r i u (D i)) ∧
    (∀ i j, WeakPartial r j (D i) (Q i j)) ∧ jetNorm r u D Q ≤ M

def EntireSlice (n : Medium) (k : ℝ) (u : Field) (M : ℝ) :=
  Htwo 6 u M ∧ LocalEquation 6 n (k:ℂ) u

theorem Htwo.first {r M : ℝ} {u : Field} (h : Htwo r u M) :
    Continuous u ∧ ∃ D : FirstJet, (∀ i, WeakPartial r i u (D i)) ∧
      diskNorm r u+‖D 0‖+‖D 1‖ ≤ M := by
  obtain ⟨hc,D,Q,hD,hQ,he⟩ := h
  refine ⟨hc,D,hD,?_⟩
  unfold jetNorm at he
  linarith only [he,norm_nonneg (Q 0 0),norm_nonneg (Q 0 1),norm_nonneg (Q 1 0),
    norm_nonneg (Q 1 1)]


#print axioms zeroTest.add
#print axioms zeroTest.scale
#print axioms Htwo.first

end Helmholtz.Direct.Comparison
end
