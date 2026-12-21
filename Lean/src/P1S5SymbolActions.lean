import P1S5SymbolFlow
import P1S5Newton

/-!
Class C. Lemma 5.9, source/main.tex 3030–3056, 3092–3104.
The uniform symbol estimate survives all actual compositions,
differences and Newton interpolation. Gains are required only
of the increment of each map.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair

def SymStep (F : Family) :=
  ∀ ⦃A : Set Plane⦄ ⦃N D : ℕ⦄ ⦃α b : ℝ⦄ ⦃a : ScaleGen⦄ ⦃x : ScaleJet⦄,
    0 ≤ b → GenSymbols A N α b D a → Symbols A N α 0 D x →
    Symbols A N α (1/2+b) D (fun h u t => F (a h u t) (x h u t))

def SymMap (F : Family) := SymStep (diff F)

variable {A : Set Plane} {N D : ℕ} {α b : ℝ} {x : ScaleJet}
    {a : ScaleGen} {F G : Family}

theorem GenSymbols.bar (ha : GenSymbols A N α b D a) :
    GenSymbols A N α b D (fun h u t => barData (a h u t)) :=
  fun k l hk => (ha k l hk).bar

theorem SymMap.budget (hf : SymMap F) (hb : 0 ≤ b)
    (ha : GenSymbols A N α b D a) (hx : Symbols A N α 0 D x) :
    Symbols A N α 0 D (fun h u t => F (a h u t) (x h u t)) := by
  intro n r hn
  have hu := (hf hb ha hx n r hn).relax (q:=weight α n r+0) (by linarith)
  simpa only [diff,sub_add_cancel] using hu.add (hx n r hn)

theorem SymStep.precompose (hf : SymStep F) (hg : SymMap G) :
    SymStep (fun a x => F a (G a x)) := by
  intro A N D α b a x hb ha hx
  exact hf hb ha (hg.budget hb ha hx)

theorem SymMap.comp (hf : SymMap F) (hg : SymMap G) :
    SymMap (fun a x => F a (G a x)) := by
  intro A N D α b a x hb ha hx n r hn
  have h₁ := hf hb ha (hg.budget hb ha hx) n r hn
  have h₂ := hg hb ha hx n r hn
  apply (h₁.add h₂).congr
  intro h hh u hu
  funext t
  simp only [diff]
  ring

theorem SymMap.bar (hf : SymMap F) : SymMap (fun a => F (barData a)) := by
  intro A N D α b a x hb ha hx
  exact hf hb ha.bar hx

theorem SymMap.difference (hf : SymMap F) (n : ℕ) : SymStep (iterDiff F n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have he : iterDiff F (n+1) =
        fun a x i => iterDiff F n a (F a x) i - iterDiff F n a x i := by
      funext a x i
      unfold iterDiff
      rw [Function.iterate_succ_apply']
      rfl
    rw [he]
    intro A N D α b a x hb ha hx j r hj
    exact (ih.precompose hf hb ha hx j r hj).sub (ih hb ha hx j r hj)

theorem SymMap.interpolated (hf : SymMap F) (w : ℂ) (n : ℕ) :
    SymMap (orbitN F w n) := by
  induction n with
  | zero =>
    intro A N D α b a x hb ha hx j r hj
    simp only [diff,orbitN,interpolant,Polynomial.eval_C,sub_self]
    exact Symbol.zero _ _ _
  | succ n ih =>
    have he : diff (orbitN F w (n+1)) = fun a x i => diff (orbitN F w n) a x i +
        (newton (n+1)).eval w * iterDiff F n a x i := by
      funext a x i
      simp only [diff,orbitN,interpolant,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_C,iterDiff]
      ring
    unfold SymMap
    rw [he]
    intro A N D α b a x hb ha hx j r hj
    exact (ih hb ha hx j r hj).add ((hf.difference n hb ha hx j r hj).scale _)

theorem SymMap.half (hf : SymMap F) (w : ℂ) : SymMap (halfIter F w) := by
  intro A N D α b a x hb ha hx n r hn
  simp only [half_eval]
  exact hf.interpolated w (n+1) hb ha hx n r hn

theorem symbol_forward : SymMap (fun a => action a) := by
  intro A N D α b a x hb ha hx
  exact symbol_change ha hb hx 1

theorem symbol_backward : SymMap (fun a => (action a).symm) := by
  intro A N D α b a x hb ha hx
  exact symbol_change ha hb hx (-1)

theorem symbol_pair : SymMap (fun a => pairAction a) :=
  ((symbol_forward.comp symbol_forward.bar).half (1/2)).comp symbol_backward.bar

theorem symbol_inverse : SymMap (fun a => (pairAction a).symm) :=
  symbol_forward.bar.comp ((symbol_forward.comp symbol_forward.bar).half (-(1/2)))

#print axioms GenSymbols.bar
#print axioms SymMap.budget
#print axioms SymStep.precompose
#print axioms SymMap.comp
#print axioms SymMap.bar
#print axioms SymMap.difference
#print axioms SymMap.interpolated
#print axioms SymMap.half
#print axioms symbol_forward
#print axioms symbol_backward
#print axioms symbol_pair
#print axioms symbol_inverse
end Helmholtz.P1S5Flow
end
