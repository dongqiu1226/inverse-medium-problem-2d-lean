import P1S5Top
import P1S5Newton

/-!
Class C. Lemma 5.9, source/main.tex 3030–3056, 3092–3103.
All finite compositions and both interpolated actions preserve the
continuity of the highest angular derivative.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration.MetricPair
set_option maxHeartbeats 1550000

def Regular (F : Family) :=
  ∀ ⦃D : ℕ⦄ ⦃a : ℝ → GeneratorData⦄ ⦃x : ℝ → AngularJet⦄,
    CData a D → CJet x D → CJet (fun t => F (a t) (x t)) D

variable {D : ℕ} {a : ℝ → GeneratorData} {x y : ℝ → AngularJet} {F G : Family}

theorem CJet.add (hx : CJet x D) (hy : CJet y D) :
    CJet (fun t i => x t i + y t i) D :=
  fun n r hn => (hx n r hn).add (hy n r hn)

theorem CJet.sub (hx : CJet x D) (hy : CJet y D) :
    CJet (fun t i => x t i - y t i) D :=
  fun n r hn => (hx n r hn).sub (hy n r hn)

theorem CJet.scale (hx : CJet x D) (z : ℂ) :
    CJet (fun t i => z*x t i) D :=
  fun n r hn => continuous_const.mul (hx n r hn)

theorem CData.bar (ha : CData a D) : CData (fun t => barData (a t)) D :=
  fun n r hn => (ha n r hn).star

theorem Regular.comp (hf : Regular F) (hg : Regular G) :
    Regular (fun a x => F a (G a x)) := by
  intro D a x ha hx
  exact hf ha (hg ha hx)

theorem Regular.difference (hf : Regular F) (n : ℕ) : Regular (iterDiff F n) := by
  induction n with
  | zero =>
    intro D a x ha hx
    exact (hf ha hx).sub hx
  | succ n ih =>
    have he : iterDiff F (n+1) =
        fun a x i => iterDiff F n a (F a x) i - iterDiff F n a x i := by
      funext a x i
      unfold iterDiff
      rw [Function.iterate_succ_apply']
      rfl
    rw [he]
    intro D a x ha hx
    exact (ih ha (hf ha hx)).sub (ih ha hx)

theorem Regular.interpolated (hf : Regular F) (z : ℂ) (n : ℕ) :
    Regular (orbitN F z n) := by
  induction n with
  | zero =>
    intro D a x ha hx
    have he : (fun t => orbitN F z 0 (a t) (x t)) = x := by
      funext t i
      simp only [orbitN,interpolant,Polynomial.eval_C]
    rw [he]
    exact hx
  | succ n ih =>
    have he : orbitN F z (n+1) = fun a x i => orbitN F z n a x i +
        (newton (n+1)).eval z * iterDiff F n a x i := by
      funext a x i
      simp only [orbitN,interpolant,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_C,iterDiff]
    rw [he]
    intro D a x ha hx
    exact (ih ha hx).add (((hf.difference n) ha hx).scale _)

theorem Regular.half (hf : Regular F) (z : ℂ) : Regular (halfIter F z) := by
  intro D a x ha hx n r hn
  have hu := hf.interpolated z (n+1) ha hx n r hn
  unfold orbitN at hu
  unfold halfIter orbit order
  exact hu

theorem Regular.bar (hf : Regular F) : Regular (fun a => F (barData a)) := by
  intro D a x ha hx
  exact hf ha.bar hx

theorem action_regular : Regular (fun a => action a) := by
  intro D a x ha hx
  exact evolve_cont ha hx 1

theorem inverse_regular : Regular (fun a => (action a).symm) := by
  intro D a x ha hx
  exact evolve_cont ha hx (-1)

theorem pair_regular : Regular (fun a => pairAction a) :=
  ((action_regular.comp action_regular.bar).half (1/2)).comp inverse_regular.bar

theorem pair_inverse_regular : Regular (fun a => (pairAction a).symm) :=
  action_regular.bar.comp ((action_regular.comp action_regular.bar).half (-(1/2)))

#print axioms CJet.add
#print axioms CJet.sub
#print axioms CJet.scale
#print axioms CData.bar
#print axioms Regular.comp
#print axioms Regular.difference
#print axioms Regular.interpolated
#print axioms Regular.half
#print axioms Regular.bar
#print axioms action_regular
#print axioms inverse_regular
#print axioms pair_regular
#print axioms pair_inverse_regular
end Helmholtz.P1S5Flow
end
