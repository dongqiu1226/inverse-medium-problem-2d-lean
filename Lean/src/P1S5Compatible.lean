import P1S5Chain
import P1S5Newton

/-!
Class C. Lemma 5.9, source/main.tex 3030–3056, 3092–3103.
All finite compositions and both interpolated actions preserve the
angular derivative identities.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration.MetricPair
set_option maxHeartbeats 1550000

def Preserves (F : Family) :=
  ∀ ⦃D : ℕ⦄ ⦃a : ℝ → GeneratorData⦄ ⦃x : ℝ → AngularJet⦄,
    DataChain a D → JetChain x D → JetChain (fun t => F (a t) (x t)) D

variable {D : ℕ} {a : ℝ → GeneratorData} {x y : ℝ → AngularJet} {F G : Family}

theorem JetChain.add (hx : JetChain x D) (hy : JetChain y D) :
    JetChain (fun t i => x t i + y t i) D :=
  fun n r hn θ => (hx n r hn θ).add (hy n r hn θ)

theorem JetChain.sub (hx : JetChain x D) (hy : JetChain y D) :
    JetChain (fun t i => x t i - y t i) D :=
  fun n r hn θ => (hx n r hn θ).sub (hy n r hn θ)

theorem JetChain.scale (hx : JetChain x D) (z : ℂ) :
    JetChain (fun t i => z*x t i) D :=
  fun n r hn θ => (hx n r hn θ).const_mul z

theorem DataChain.bar (ha : DataChain a D) : DataChain (fun t => barData (a t)) D :=
  fun n r hn θ => (ha n r hn θ).star

theorem Preserves.comp (hf : Preserves F) (hg : Preserves G) :
    Preserves (fun a x => F a (G a x)) := by
  intro D a x ha hx
  exact hf ha (hg ha hx)

theorem Preserves.difference (hf : Preserves F) (n : ℕ) : Preserves (iterDiff F n) := by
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

theorem Preserves.interpolated (hf : Preserves F) (z : ℂ) (n : ℕ) :
    Preserves (orbitN F z n) := by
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

theorem Preserves.half (hf : Preserves F) (z : ℂ) : Preserves (halfIter F z) := by
  intro D a x ha hx n r hn θ
  exact hf.interpolated z (n+1) ha hx n r hn θ

theorem Preserves.bar (hf : Preserves F) : Preserves (fun a => F (barData a)) := by
  intro D a x ha hx
  exact hf ha.bar hx

theorem action_preserves : Preserves (fun a => action a) := by
  intro D a x ha hx
  exact evolve_chain ha hx 1

theorem inverse_preserves : Preserves (fun a => (action a).symm) := by
  intro D a x ha hx
  exact evolve_chain ha hx (-1)

theorem pair_preserves : Preserves (fun a => pairAction a) :=
  ((action_preserves.comp action_preserves.bar).half (1/2)).comp inverse_preserves.bar

theorem pair_inverse_preserves : Preserves (fun a => (pairAction a).symm) :=
  action_preserves.bar.comp ((action_preserves.comp action_preserves.bar).half (-(1/2)))

#print axioms JetChain.add
#print axioms JetChain.sub
#print axioms JetChain.scale
#print axioms DataChain.bar
#print axioms Preserves.comp
#print axioms Preserves.difference
#print axioms Preserves.interpolated
#print axioms Preserves.half
#print axioms Preserves.bar
#print axioms action_preserves
#print axioms inverse_preserves
#print axioms pair_preserves
#print axioms pair_inverse_preserves
end Helmholtz.P1S5Flow
end
