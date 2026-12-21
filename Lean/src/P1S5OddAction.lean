import P1S5Turn
import P1S5Built

/-!
Class C. Lemma 5.9, source/main.tex 3027–3038, 3050–3058.
Antiperiodicity through the half-iterate. Each Newton difference
intertwines the sign change before interpolation is performed.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration.MetricPair
set_option maxHeartbeats 1050000

def Equivariant (F : Family) := ∀ a x, F (turn a) (-x) = -F a x

variable {F G : Family}

theorem Equivariant.comp (hf : Equivariant F) (hg : Equivariant G) :
    Equivariant (fun a x => F a (G a x)) := by
  intro a x
  change F (turn a) (G (turn a) (-x)) = -F a (G a x)
  rw [hg,hf]

theorem Equivariant.bar (hf : Equivariant F) :
    Equivariant (fun a => F (barData a)) := by
  intro a x
  change F (barData (turn a)) (-x) = -F (barData a) x
  rw [← turn_bar,hf]

theorem Equivariant.iterDiff (hf : Equivariant F) (n : ℕ) :
    Equivariant (iterDiff F n) := by
  intro a x
  induction n generalizing x with
  | zero =>
    funext i
    change F (turn a) (-x) i - (-x) i = -(F a x i - x i)
    rw [hf,Pi.neg_apply,Pi.neg_apply]
    ring
  | succ n ih =>
    funext i
    have he (a : GeneratorData) (x : AngularJet) :
        Helmholtz.P1S5Flow.iterDiff F (n+1) a x i =
        Helmholtz.P1S5Flow.iterDiff F n a (F a x) i - Helmholtz.P1S5Flow.iterDiff F n a x i := by
      unfold Helmholtz.P1S5Flow.iterDiff
      rw [Function.iterate_succ_apply']
      rfl
    rw [Pi.neg_apply,he,he,hf,ih,ih,Pi.neg_apply,Pi.neg_apply]
    ring

theorem Equivariant.orbit (hf : Equivariant F) (z : ℂ) (n : ℕ) :
    Equivariant (orbitN F z n) := by
  intro a x
  induction n with
  | zero =>
    funext i
    simp only [orbitN,Pi.neg_apply,interpolant,Polynomial.eval_C]
  | succ n ih =>
    funext i
    have he (a : GeneratorData) (x : AngularJet) :
        orbitN F z (n+1) a x i = orbitN F z n a x i +
          (newton (n+1)).eval z * Helmholtz.P1S5Flow.iterDiff F n a x i := by
      simp only [orbitN,Helmholtz.P1S5Flow.iterDiff,interpolant,Polynomial.eval_C,
        Polynomial.eval_add,Polynomial.eval_mul]
    rw [Pi.neg_apply,he,he,ih,hf.iterDiff,Pi.neg_apply,Pi.neg_apply]
    ring

theorem Equivariant.half (hf : Equivariant F) (z : ℂ) :
    Equivariant (halfIter F z) := by
  intro a x
  funext i
  have hu := congrFun (hf.orbit z (order i+1) a x) i
  simp only [orbitN,Pi.neg_apply] at hu
  simp only [halfIter,Helmholtz.Concentration.MetricPair.orbit,Pi.neg_apply]
  exact hu

theorem turn_forward : Equivariant (fun a => action a) :=
  fun a x => evolve_turn a x 1

theorem turn_backward : Equivariant (fun a => (action a).symm) :=
  fun a x => evolve_turn a x (-1)

theorem turn_left : Equivariant left :=
  ((turn_forward.comp turn_forward.bar).half (1/2)).comp turn_backward.bar

theorem turn_right : Equivariant right :=
  turn_forward.bar.comp ((turn_forward.comp turn_forward.bar).half (-(1/2)))

#print axioms Equivariant.comp
#print axioms Equivariant.bar
#print axioms Equivariant.iterDiff
#print axioms Equivariant.orbit
#print axioms Equivariant.half
#print axioms turn_forward
#print axioms turn_backward
#print axioms turn_left
#print axioms turn_right
end Helmholtz.P1S5Flow
end
