import P1S5Local

/-!
Class C. Lemma 5.9, source/main.tex 3030–3038, 3092–3103.
Locality in both indices is retained by the two triangular phase maps.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration.MetricPair
set_option maxHeartbeats 1150000

variable {F : Family} {n r : ℕ} {x y : AngularJet}

theorem Local.difference (hf : Local F) (a : GeneratorData) (k : ℕ)
    (he : Agree n r x y) : iterDiff F k a x (n,r) = iterDiff F k a y (n,r) := by
  induction k generalizing x y with
  | zero => exact hf a he
  | succ k ih =>
    have hu (x : AngularJet) : iterDiff F (k+1) a x (n,r) =
        iterDiff F k a (F a x) (n,r) - iterDiff F k a x (n,r) := by
      unfold iterDiff
      rw [Function.iterate_succ_apply']
      rfl
    rw [hu,hu,ih (hf.agree a he),ih he]

theorem Local.orbit (hf : Local F) (z : ℂ) (k : ℕ) : Local (orbitN F z k) := by
  induction k with
  | zero =>
    intro a n r x y he
    simp [diff,orbitN,interpolant]
  | succ k ih =>
    have hu (a : GeneratorData) (x : AngularJet) (i : Index) :
        diff (orbitN F z (k+1)) a x i = diff (orbitN F z k) a x i +
          (newton (k+1)).eval z * iterDiff F k a x i := by
      simp only [diff,orbitN,interpolant,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_C,iterDiff]
      ring
    intro a n r x y he
    rw [hu,hu,ih a he,hf.difference a k he]

theorem Local.half (hf : Local F) (z : ℂ) : Local (halfIter F z) := by
  intro a n r x y he
  rw [half_eval,half_eval]
  exact hf.orbit z (n+1) a he

theorem forward_local : Local (fun a => action a) := evolve_local 1

theorem inverse_local : Local (fun a => (action a).symm) := evolve_local (-1)

theorem left_local : Local left :=
  ((forward_local.comp forward_local.bar).half (1/2)).comp inverse_local.bar

theorem right_local : Local right :=
  forward_local.bar.comp ((forward_local.comp forward_local.bar).half (-(1/2)))

#print axioms Local.difference
#print axioms Local.orbit
#print axioms Local.half
#print axioms forward_local
#print axioms inverse_local
#print axioms left_local
#print axioms right_local
end Helmholtz.P1S5Flow
end
