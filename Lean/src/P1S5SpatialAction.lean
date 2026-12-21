import P1S5SpatialEvolution
import P1S5Newton

/-!
Class C. Lemma 5.9, source/main.tex 3030–3056, 3092–3103.
All finite compositions and both interpolated actions preserve the
spatial regularity.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration.MetricPair Helmholtz.Concentration
set_option maxHeartbeats 1550000

def MapsSpatial (F : Family) :=
  ∀ ⦃z : Plane⦄ ⦃D : ℕ⦄ ⦃a : GenField⦄ ⦃x : JetField⦄,
    SData z a D → SJet z x D → SJet z (fun y t => F (a y t) (x y t)) D

variable {z : Plane} {D : ℕ} {a : GenField} {x y : JetField} {F G : Family}

theorem SJet.add (hx : SJet z x D) (hy : SJet z y D) :
    SJet z (fun v t i => x v t i + y v t i) D :=
  fun n r hn => (hx n r hn).add (hy n r hn)

theorem SJet.sub (hx : SJet z x D) (hy : SJet z y D) :
    SJet z (fun v t i => x v t i - y v t i) D :=
  fun n r hn => (hx n r hn).sub (hy n r hn)

theorem SJet.scale (hx : SJet z x D) (w : ℂ) :
    SJet z (fun v t i => w*x v t i) D :=
  fun n r hn => (hx n r hn).scale w

theorem SData.bar (ha : SData z a D) : SData z (fun v t => barData (a v t)) D :=
  fun n r hn => (ha n r hn).bar

theorem MapsSpatial.comp (hf : MapsSpatial F) (hg : MapsSpatial G) :
    MapsSpatial (fun a x => F a (G a x)) := by
  intro u D a x ha hx
  exact hf ha (hg ha hx)

theorem MapsSpatial.difference (hf : MapsSpatial F) (n : ℕ) : MapsSpatial (iterDiff F n) := by
  induction n with
  | zero =>
    intro u D a x ha hx
    exact (hf ha hx).sub hx
  | succ n ih =>
    have he : iterDiff F (n+1) =
        fun a x i => iterDiff F n a (F a x) i - iterDiff F n a x i := by
      funext a x i
      unfold iterDiff
      rw [Function.iterate_succ_apply']
      rfl
    rw [he]
    intro u D a x ha hx
    exact (ih ha (hf ha hx)).sub (ih ha hx)

theorem MapsSpatial.interpolated (hf : MapsSpatial F) (w : ℂ) (n : ℕ) :
    MapsSpatial (orbitN F w n) := by
  induction n with
  | zero =>
    intro u D a x ha hx
    have he : (fun v t => orbitN F w 0 (a v t) (x v t)) = x := by
      funext v t i
      simp only [orbitN,interpolant,Polynomial.eval_C]
    rw [he]
    exact hx
  | succ n ih =>
    have he : orbitN F w (n+1) = fun a x i => orbitN F w n a x i +
        (newton (n+1)).eval w * iterDiff F n a x i := by
      funext a x i
      simp only [orbitN,interpolant,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_C,iterDiff]
    rw [he]
    intro u D a x ha hx
    exact (ih ha hx).add (((hf.difference n) ha hx).scale _)

theorem MapsSpatial.half (hf : MapsSpatial F) (w : ℂ) : MapsSpatial (halfIter F w) := by
  intro u D a x ha hx n r hn
  exact hf.interpolated w (n+1) ha hx n r hn

theorem MapsSpatial.bar (hf : MapsSpatial F) : MapsSpatial (fun a => F (barData a)) := by
  intro u D a x ha hx
  exact hf ha.bar hx

theorem action_spatial : MapsSpatial (fun a => action a) := by
  intro u D a x ha hx
  exact spatial_evolve ha hx 1

theorem inverse_spatial : MapsSpatial (fun a => (action a).symm) := by
  intro u D a x ha hx
  exact spatial_evolve ha hx (-1)

theorem pair_spatial : MapsSpatial (fun a => pairAction a) :=
  ((action_spatial.comp action_spatial.bar).half (1/2)).comp inverse_spatial.bar

theorem pair_inverse_spatial : MapsSpatial (fun a => (pairAction a).symm) :=
  action_spatial.bar.comp ((action_spatial.comp action_spatial.bar).half (-(1/2)))

#print axioms SJet.add
#print axioms SJet.sub
#print axioms SJet.scale
#print axioms SData.bar
#print axioms MapsSpatial.comp
#print axioms MapsSpatial.difference
#print axioms MapsSpatial.interpolated
#print axioms MapsSpatial.half
#print axioms MapsSpatial.bar
#print axioms action_spatial
#print axioms inverse_spatial
#print axioms pair_spatial
#print axioms pair_inverse_spatial
end Helmholtz.P1S5Flow
end
