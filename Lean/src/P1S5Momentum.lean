import P1S5Flux
import P1S5Centering

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
The increment in the momentum is the sum of two increments, one
from changing the base direction and one from the positive powers
of λ. The full momentum is precisely the one in P1Flow.generator.
-/
noncomputable section
namespace Helmholtz.P1S5Taylor
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair
open Helmholtz.P1Flow Polynomial
set_option maxHeartbeats 1450000

def angularRows (Φ : PhaseJet) (z : Plane) (t : ℝ) : Rows :=
  fun i l => iteratedDeriv (l+1) (Φ i z) t

variable {Φ : PhaseJet} {z z' : Plane} {t : ℝ} {J : ℕ} {b : ℝ → ℝ} {x : AngularJet}

theorem momentum_asPoly (J : ℕ) (Φ : PhaseJet) (z : Plane) (t : ℝ) (a : ℕ → ℂ) :
    Same J (evaluate J a (angularRows Φ z t)) (asPoly (momentum J Φ z t a)) := by
  apply asPoly_same
  intro i
  rw [evaluate_coeff (Nat.le_of_lt_succ i.isLt),momentum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => ?_
  unfold angularRows
  ring

theorem velocity_momentum (hb : deriv (Φ 0 z) = fun u => (b u:ℂ))
    (hx : ∀ i l, i+l < J → iteratedDeriv (l+1) (Φ (i+1) z) t = x (i,l+1))
    (a : ℕ → ℂ) :
    Same J (evaluate J a (velocity x)+increment J a t b)
      (asPoly (momentum J Φ z t a)-C (b t:ℂ)) := by
  let u := fun l => iteratedDeriv l (fun v => (b v:ℂ)) t
  have he : Same J (evaluate J a (velocity x + single u))
      (evaluate J a (angularRows Φ z t)) := by
    apply evaluate_congr
    intro i l hi
    cases i with
    | zero =>
      simp only [Pi.add_apply,single,if_true,velocity,raise,zero_add,u,angularRows,
        iteratedDeriv_succ',hb]
    | succ i =>
      simpa only [Pi.add_apply,single,Nat.succ_ne_zero,if_false,velocity,raise,add_zero,
        angularRows] using (hx i l (by omega)).symm
  rw [evaluate_add,evaluate_single] at he
  rw [increment,← add_sub_assoc]
  exact (he.trans (momentum_asPoly J Φ z t a)).sub (.refl _)

theorem momentum_gap (h : ∀ i ≤ J, ∀ r ≤ J+1,
    table Φ z z' t i r = iteratedDeriv r (Φ i z') t - iteratedDeriv r (Φ i z) t)
    (a : ℕ → ℂ) :
    (fun i : Fin (J+1) => momentum J Φ z t a i + substituted Φ J z z' t a 1 i.val) =
      momentum J Φ z' t a := by
  funext j
  unfold momentum substituted
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [Finset.mem_range] at hi hl
  have hj := j.isLt
  have he := h i (by omega) (l+1) (by omega)
  unfold table at he
  rw [he]
  ring

#print axioms momentum_asPoly
#print axioms velocity_momentum
#print axioms momentum_gap
end Helmholtz.P1S5Taylor
end
