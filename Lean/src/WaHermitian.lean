import WaUniform

/-! Lemma 2.2, lines 482–484. The contrast term left over by factoring the
jump is real. All conjugations use the convention that the second argument
of the complex inner product is linear. -/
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

def Hermitian (B : Resolvent) :=
  ∀ u v : Ltwo, inner ℂ (B u) v = inner ℂ u (B v)

theorem strength_symmetric (h : Contrast n m A) (k : ℝ) : Hermitian (strength k A) := by
  intro u v
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [contrast_action h k u,contrast_action h k v] with x hx hy
  rw [hx,hy,RCLike.inner_apply,RCLike.inner_apply]
  simp only [map_mul,map_pow,map_sub,Complex.conj_ofReal]
  ring

theorem real_diagonal {B : Resolvent} (hb : Hermitian B) (w : Ltwo) :
    (inner ℂ w (B w)).im = 0 := by
  have e : conj (inner ℂ w (B w)) = inner ℂ w (B w) :=
    (inner_conj_symm _ _).trans (hb w w)
  have he := congrArg Complex.im e
  rw [Complex.conj_im] at he
  linarith

def testBack (R B : Resolvent) (w : Ltwo) :=
  w + B (ContinuousLinearMap.adjoint R w)

theorem transfer_pair {B : Resolvent} (hb : Hermitian B) (R : Resolvent) (w f : Ltwo) :
    inner ℂ (testBack R B w) f = inner ℂ w (f+R (B f)) := by
  rw [testBack,inner_add_left,hb,ContinuousLinearMap.adjoint_inner_left,inner_add_right]

theorem jump_diagonal {B : Resolvent} (hb : Hermitian B)
    (hv : R = G+R*B*G) (w : Ltwo) :
    (inner ℂ (testBack R B w) (G (testBack R B w))).im = (inner ℂ w (R w)).im := by
  have h₁ : ∀ y : Ltwo, G y+R (B (G y)) = R y :=
    fun y ↦ congrArg (fun T : Resolvent ↦ T y) hv.symm
  have h₂ := ContinuousLinearMap.adjoint_inner_left R (B (ContinuousLinearMap.adjoint R w)) w
  rw [transfer_pair hb,h₁,testBack,map_add,inner_add_right,Complex.add_im,
    ← h₂,real_diagonal hb,add_zero]

#print axioms strength_symmetric
#print axioms real_diagonal
#print axioms transfer_pair
#print axioms jump_diagonal
end Helmholtz.WaveWindow.Control
end
